"""Finite cross-checks for tolerant Tverberg counting, Python 3.10+.
From the manuscript directory run python3 -B -S verification/code/threshold.py (no dependencies or external inputs).
Every geometric check uses integers. Real-valued tail checks are numerical
sanity checks only. No finite experiment verifies the asymptotic theorem.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, exp, log, log1p, sqrt

if not __debug__:
    raise SystemExit("Run without -O so that all checks are enabled.")


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def groups(word, r):
    result = [0] * r
    for j, color in enumerate(word):
        result[color] |= 1 << j
    return result


def deletion_depth(hulls, blocks):
    """Minimum deletions destroying intersection. The empty hull has mask 0."""
    active = sum(blocks)
    for k in range(active.bit_count() + 1):
        for selected in combinations(bits(active), k):
            remaining = active ^ sum(selected)
            intersection = -1
            for group in blocks:
                intersection &= hulls[group & remaining]
            if not intersection:
                return k
    raise AssertionError("Deleting every point must work")


def line_check():
    total = 0
    for points in (range(6), (0, 0, 1, 1, 1, 2, 3), (0, 0, 0, 0)):
        n = len(points)
        hulls = [0]
        for mask in range(1, 1 << n):
            values = [points[b.bit_length()-1] for b in bits(mask)]
            hulls.append(sum(1 << i for i,x in enumerate(points)
                             if min(values) <= x <= max(values)))
        cuts = {0, (1 << n)-1}
        for x in points:
            cuts.add(sum(1 << j for j,y in enumerate(points) if y <= x))
        for r in (2, 3, 4):
            for word in product(range(r), repeat=n):
                blocks = groups(word, r)
                exact = deletion_depth(hulls, blocks)
                # Failure of common interval is witnessed by two ordered colors.
                sep = min((a & cut).bit_count() + (b & ~cut).bit_count()
                          for i,a in enumerate(blocks)
                          for j,b in enumerate(blocks) if i != j for cut in cuts)
                assert exact == sep
                total += 1
    print("1D intervals vs ordered cuts:", total, "colorings, all tolerances")


def cross(a,b):
    x,y,z = a
    u,v,w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def planar_hulls(points, grid=False):
    """Candidates are input points and pairwise intersections of lines.
    A nonempty intersection of bounded planar polytopes has such a vertex.
    A point belongs to a hull iff it is in a simplex of dimension <= 2.
    """
    pts = [(x,y,1) for x,y in points]
    lines = {cross(a,b) for a,b in combinations(pts,2) if a != b}
    tests = set(pts)
    for a,b in combinations(lines,2):
        q = cross(a,b)
        if q[2]:
            tests.add(q if q[2] > 0 else tuple(-v for v in q))
    if grid:
        xs,ys = zip(*points)
        tests = {(x,y,1) for x in range(min(xs),max(xs)+1)
                 for y in range(min(ys),max(ys)+1)}
    hulls = [0] * (1 << len(pts))
    for k,q in enumerate(sorted(tests)):
        for i,p in enumerate(pts):
            if cross(q,p) == (0,0,0):
                hulls[1 << i] |= 1 << k
        for i,j in combinations(range(len(pts)),2):
            a,b = pts[i],pts[j]
            if dot(cross(a,b),q) == 0 and all(
                min(a[h],b[h])*q[2] <= q[h] <= max(a[h],b[h])*q[2] for h in (0,1)):
                hulls[(1 << i)|(1 << j)] |= 1 << k
        for i,j,l in combinations(range(len(pts)),3):
            a,b,c = pts[i],pts[j],pts[l]
            if not dot(cross(a,b),c):
                continue
            signs = dot(cross(a,b),q),dot(cross(b,c),q),dot(cross(c,a),q)
            if min(signs) >= 0 or max(signs) <= 0:
                hulls[(1 << i)|(1 << j)|(1 << l)] |= 1 << k
    for m in range(1, len(hulls)):
        for b in bits(m):
            hulls[m] |= hulls[m ^ b]
    return hulls


def positive_circuit(columns):
    """Nullity one, with the unique dependence of one strict sign.
    Row elimination uses arbitrary-precision integers, no rank tolerance.
    """
    n = len(columns)
    rows = [list(row) for row in zip(*columns)]
    pivots = []
    for j in range(n):
        k = len(pivots)
        idx = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if idx is None:
            continue
        rows[k],rows[idx] = rows[idx],rows[k]
        pivot = rows[k]
        for i,row in enumerate(rows):
            if i != k and row[j]:
                rows[i] = [pivot[j]*a-row[j]*b for a,b in zip(row,pivot)]
        pivots.append(j)
    if len(pivots) != n-1:
        return False
    free = next(j for j in range(n) if j not in pivots)
    return all(row[j]*row[free] < 0 for j,row in zip(pivots, rows))


def plane_check(points,r):
    n = len(points)
    hulls = planar_hulls(points)
    # Independent criterion. A positive dependence of the lifted vectors
    # equates all r homogeneous barycenters. A minimal support is a circuit.
    def lift(j,c):
        return tuple(v*(int(c == i)-int(c == r-1))
                     for i in range(r-1) for v in (*points[j],1))
    @lru_cache(None)
    def intersects(blocks):
        if 0 in blocks:
            return False
        for c,block in enumerate(blocks):
            for b in bits(block):
                if intersects(blocks[:c]+(block ^ b,)+blocks[c+1:]):
                    return True
        if sum(blocks).bit_count() > 3*(r-1)+1:
            return False
        return positive_circuit([lift(b.bit_length()-1,c)
                                 for c,mask in enumerate(blocks) for b in bits(mask)])
    hist = Counter()
    for word in product(range(r), repeat=n):
        blocks = groups(word,r)
        depth = deletion_depth(hulls,blocks)
        for k in range(n+1):
            if any(not intersects(tuple(m & ~sum(rem) for m in blocks))
                   for rem in combinations(bits((1 << n)-1),k)):
                break
        assert depth == k
        hist[k] += 1
    print("2D hulls vs positive circuits: r =",r,"depth counts",dict(sorted(hist.items())))


def simplex_check():
    sizes = (3,3,2)
    points = [p for p,k in zip(((0,0),(1,0),(0,1)),sizes) for _ in range(k)]
    hulls = planar_hulls(points)
    for r in (2,3):
        hist = Counter()
        for word in product(range(r),repeat=len(points)):
            depth = deletion_depth(hulls,groups(word,r))
            j = predicted = 0
            for k in sizes:
                predicted += min(word[j:j+k].count(c) for c in range(r))
                j += k
            assert predicted == depth
            hist[depth] += 1
        # Independent occupancy polynomial via the number of assignments
        # with each color used at least a given number of times at a site.
        @lru_cache(None)
        def at_least(k,c,h):
            if c == 1:
                return int(k >= h)
            return sum(comb(k,i)*at_least(k-i,c-1,h) for i in range(h,k+1))
        poly = Counter({0:1})
        for k in sizes:
            new = Counter()
            for i,f in poly.items():
                for h in range(k//r+1):
                    new[i+h] += f*(at_least(k,r,h)-at_least(k,r,h+1))
            poly = new
        assert poly == hist and sum(hist.values()) == r**len(points)
        print("Simplex geometry vs minima and occupancy polynomial: r =",r,
              "depth counts",dict(sorted(hist.items())))


def rate_checks():
    """Numerical comparisons only. Binomial tail masses are integers over r**n.
    I is the Poisson rate at threshold t, B the actual binomial rate.
    """
    tested = 0
    worst_gap = 0.
    smallest = 1.
    bin_gap = 0.0
    for r in (2,3,5,9,32,101):
        for m in (1,2,3,7,13,32,64,125,256):
            n = r*m
            w = (r-1)**n
            cdf = 0
            for t in range(m+1):
                cdf += w
                log_tail = log(cdf) - n*log(r)
                s = m-t
                term = t*log(t/m) if t else 0
                I = s + term
                B = term + (n-t)*log1p(s/(n-m))
                cap = log(I+2)
                lam = min(cap,log(m/t)) if t else cap
                gap = I - (m*(1-exp(-lam))-t*lam)
                # The manuscript uses the exact binomial dual, capped at log(2+J).
                j = max(0.0, B)
                lc = log(2+j)
                lb = min(lc, log((n-t)/((r-1)*t))) if t else lc
                eta = -r*log1p(-(1-exp(-lb))/r)
                cap_cost = j - (eta*m-lb*t)
                assert -2e-9 <= cap_cost <= 16+2e-9
                bin_gap = max(bin_gap,cap_cost)
                log_scaled = log_tail+B+log1p(sqrt(max(0,I)))
                tol = 2e-9
                assert -tol <= B-I <= s*s/(2*(n-m))+tol
                assert -tol <= gap <= 2/(1-log(2))+tol
                assert log_tail <= -B+tol
                # Deliberately loose polynomial prefactor on this finite grid.
                assert log_scaled > log(0.01)
                smallest = min(smallest,exp(log_scaled))
                worst_gap = max(worst_gap,gap)
                tested += 1
                w,rem = divmod(w*(n-t),(t+1)*(r-1))
                assert rem == 0
    print("Max binomial clipping loss on this grid:", round(bin_gap, 6))
    print("Binomial tails:",tested,"finite cases, min tail*exp(B)*(1+sqrt(I))",
          round(smallest,5),"max Poisson tangent loss",round(worst_gap,5))


def active_site_identity():
    """Integer check of the binomial reweighting in the short proof."""
    from fractions import Fraction as F
    tests = 0
    for n in range(1,19):
        for r in range(2,11):
            for k in range(1,r+1):
                # Compute tilted weights by two different normalized laws.
                def pmf(q,p):
                    return comb(n,q)*p**q*(1-p)**(n-q)
                for q in range(n+1):
                    lhs = pmf(q,F(k,r))*F(k-1,k)**q
                    rhs = F(r-1,r)**n * pmf(q,F(k-1,r-1))
                    assert lhs == rhs
                    tests += 1
                assert sum(comb(n,q)*(k-1)**q*(r-k)**(n-q)
                           for q in range(n+1)) == (r-1)**n
    print("Exact active-site identity:", tests, "masses")


def lattice_check():
    """The four vertices of the unit square give a minimal integer Helly witness."""
    sites = [(0,0), (1,0), (1,1), (0,1)]
    points = [p for p in sites for _ in range(2)]
    full, lattice = planar_hulls(points), planar_hulls(points,grid=True)
    for r in (2,3):
        counts = [0,0]
        for word in product(range(r), repeat=len(points)):
            blocks = groups(word,r)
            dep = deletion_depth(lattice,blocks)
            pred = sum(min(word[k:k+2].count(c) for c in range(r))
                       for k in range(0,8,2))
            assert dep == pred
            common = -1
            for b in blocks:
                common &= full[b]
            assert (dep == 0 or common)
            counts[0] += int(bool(common))
            counts[1] += int(dep > 0)
        assert counts[0] > counts[1]
        print("Unit square twice, r =",r,"real vs integer common point",
              counts, "out of",r**len(points))


def coupon_check():
    """Ordered distinct points versus the two independent stopping times."""
    trials = 0
    for r in (2,3,4):
        for n in range(1,9):
            def times(j):
                unseen = [0]*(j+1)
                unseen[j] = 1
                hits = [0]*(n+1)
                for l in range(1,n+1):
                    hits[l] = unseen[1]
                    unseen = [(r-i)*unseen[i]+(i+1)*(unseen[i+1] if i<j else 0)
                              for i in range(j+1)]
                return hits
            a, b = times(r), times(r-1)
            exact = sum(a[i]*b[j]*r**(n-i-j)
                        for i in range(n+1) for j in range(n-i+1))
            counted = 0
            for word in product(range(r),repeat=n):
                masks = groups(word,r)
                if all(masks):
                    left = max((z & -z).bit_length() for z in masks)
                    right = min(z.bit_length() for z in masks)
                    counted += left <= right
                trials += 1
            assert counted == exact
    print("1D zero tolerance vs independent coupon times:", trials, "colorings")


if __name__ == '__main__':
    points = [(0,0),(7,0),(8,5),(4,8),(-1,4),(1,2),(5,4),(4,3)]
    line_check()
    for r in (2,3):
        plane_check(points,r)
    simplex_check()
    rate_checks()
    coupon_check()
    lattice_check()
    active_site_identity()
    print("Finite checks passed. No asymptotic inference from this run.")

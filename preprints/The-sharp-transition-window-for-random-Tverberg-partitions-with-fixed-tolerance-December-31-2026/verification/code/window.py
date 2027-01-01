"""Finite diagnostics for the fixed-tolerance window. Python 3.10+, stdlib.
From the manuscript directory run python3 -B -S verification/code/window.py
These examples are not a proof of any limit. No data files or network required.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, log

if not __debug__:
    raise SystemExit("Remove -O. Assertions are part of these tests.")


def brute_depth(word, r, domain):
    """Delete all possible subsets. Domains here are ordered line, simplex or cube corners."""
    n = len(word)
    for k in range(n + 1):
        for deleted in combinations(range(n), k):
            by_color = [[] for _ in range(r)]
            for i, a in enumerate(word):
                if i not in deleted:
                    by_color[a].append(domain[i] if domain else i)
            if not all(by_color):
                return k
            if domain is None:
                if max(map(min, by_color)) > min(map(max, by_color)):
                    return k
            else:
                # Faces of a simplex intersect iff a common vertex survives.
                # For the unit integer cube each allowed point is a vertex.
                if not set.intersection(*(set(s) for s in by_color)):
                    return k
    raise AssertionError("The all-deleted case should always fail.")


def line_depth(word, r):
    left, right = [0]*r, [word.count(i) for i in range(r)]
    best = len(word)
    for k in range(len(word)+1):
        best = min(best, min(left[i]+right[j] for i in range(r)
                             for j in range(r) if i != j))
        if k != len(word):
            a = word[k]
            left[a] += 1
            right[a] -= 1
    return best


@lru_cache(None)
def at_least(n, r, k):
    """Number of words of length n on r symbols with all counts >= k."""
    if n < r*k:
        return 0
    if k == 0:
        return r**n
    if r == 1:
        return int(n >= k)
    return sum(comb(n,j)*at_least(n-j, r-1, k)
               for j in range(k, n-(r-1)*k+1))


def law(sizes, r):
    """Exact counts by minimum number of deletions for the Helly witness."""
    hist = Counter({0: 1})
    for n in sizes:
        step = [at_least(n, r, k)-at_least(n, r, k+1) for k in range(n//r+1)]
        assert sum(step) == r**n and min(step) >= 0
        out = Counter()
        for i, x in hist.items():
            for j, y in enumerate(step):
                out[i+j] += x*y
        hist = out
    assert sum(hist.values()) == r**sum(sizes)
    return hist


def verify_geometry():
    count = 0
    for sizes in [(4,3), (3,3,2), (2,2,2,2)]:
        domain = [s for s,b in enumerate(sizes) for _ in range(b)]
        for r in (2,3):
            hist = Counter(brute_depth(w,r,domain)
                           for w in product(range(r), repeat=len(domain)))
            assert hist == law(sizes,r)
            count += sum(hist.values())
    print("Witness sites, deletion vs occupancy counts:",count,"words")
    total, steps = 0, 0
    for r in (2,3,4):
        old = None
        for n in range(1,8):
            hist = Counter()
            for word in product(range(r),repeat=n):
                dep = brute_depth(word,r,None)
                assert dep == line_depth(word,r)
                hist[dep] += 1
                total += 1
            for t in range(4):
                if n == 1:
                    continue
                f0 = Fraction(sum(old[j] for j in range(t+1)),r**(n-1))
                f1 = Fraction(sum(hist[j] for j in range(t+1)),r**n)
                assert f0 >= f1 >= f0*Fraction(r-2,r)
                steps += 1
            old = hist
    print("Line, ordered cuts vs deletion:",total,"words,",steps,"one-step inequalities")


def verify_recombination():
    """Concrete h=2 family. Prefix/suffix covers are ordered by the cut.
    Check the product-of-choices condition rather than counting individual pairs.
    """
    n = 10
    left = [set(range(k)) for k in range(n+1)]
    right = [set(range(k,n)) for k in range(n+1)]
    labels = set(range(n))
    checks = 0
    for times in combinations(range(n+1),4):
        assert all(left[i] | right[j] == labels
                   for i in times[2:] for j in times[:2])
        checks += 1
    print("Line, four-time product choices checked:",checks)


def compositions(n,h):
    if h == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i,h-1):
                yield (i,)+tail


def verify_allocation():
    cases = 0
    for h in range(1,7):
        for t in range(6):
            for budgets in compositions(t,h):
                for r in (2,13,101):
                    for n in (r*300+1,r*10000-1):
                        m = n/r
                        b = [1/h+(k-t/h)*log(m)/m for k in budgets]
                        assert min(b)>=1/(2*h) and abs(sum(b)-1)<1e-12
                        ns = [int(n*x) for x in b]
                        missing = n-sum(ns)
                        for i in sorted(range(h), key=lambda i:n*b[i]-ns[i],
                                        reverse=True)[:missing]:
                            ns[i] += 1
                        assert sum(ns)==n
                        assert all(abs(a-y*n) <= 1.000001 for a,y in zip(ns,b))
                        for k,x in zip(budgets,b):
                            assert abs(k*log(m)-m*x-(t/h*log(m)-m/h))<1e-9
                        cases += 1
    print("Budget offsets and label rounding:", cases,"numerical checks")


def finite_example():
    print("h=3 sites, r=5. Exact success counts / total, columns t=0,1,2")
    for sizes in ((10,10,10),(14,8,8),(16,7,7)):
        hist = law(sizes,5)
        print(sizes,[sum(z for k,z in hist.items() if k>t)
                     for t in range(3)],"/",5**sum(sizes))


if __name__ == "__main__":
    verify_geometry()
    verify_recombination()
    verify_allocation()
    finite_example()
    print("Finite checks PASS. No inference of asymptotics from experiments.")

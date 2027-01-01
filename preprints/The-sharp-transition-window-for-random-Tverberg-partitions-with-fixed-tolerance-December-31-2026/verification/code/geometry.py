if not __debug__:
    raise SystemExit("Enable assertions before running this file.")

from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache

# Exact, integer 2D convex-membership using Caratheodory (points, segments, triangles).
def area(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def onseg(a,b,p): return area(a,b,p)==0 and all(min(x,y)<=z<=max(x,y) for x,y,z in zip(a,b,p))
def incltri(a,b,c,p):
    if area(a,b,c)==0: return any(onseg(u,v,p) for u,v in [(a,b),(b,c),(c,a)])
    s=[area(a,b,p),area(b,c,p),area(c,a,p)]
    return all(v>=0 for v in s) or all(v<=0 for v in s)

def audit(E,r,maxn,h):
    calls=0; width=0; active_width=0; minsite=0; prec={}
    @lru_cache(None)
    def hullmask(s):
        return sum(1<<j for j,p in enumerate(E) if p in s or any(onseg(a,b,p) for a,b in combinations(s,2)) or any(incltri(a,b,c,p) for a,b,c in combinations(s,3)))
    def ok(P,C,S):
        mask=(1<<len(E))-1
        for c in range(r):
            mask &= hullmask(tuple(sorted({P[i] for i in S if C[i]==c})))
        return bool(mask)
    for n in range(maxn+1):
        for t in range(3):
            best=r**n
            dels=[tuple(i for i in range(n) if i not in D) for k in range(min(t,n)+1) for D in combinations(range(n),k)]
            for P in combinations_with_replacement(E,n):
                total=0
                for C in product(range(r),repeat=n):
                    succ=all(ok(P,C,S) for S in dels)
                    calls+=1;total+=succ
                    if h==len(E):
                        pred=sum(min(sum(P[i]==z and C[i]==c for i in range(n)) for c in range(r)) for z in E)>t
                        assert succ==pred,(E,P,C,t)
                        minsite+=1
                best=min(best,total)
            prec[n,t]=best
            if n:
                assert best >= r*prec[n-1,t],(E,r,n,t,'monotone')
                if r>h:
                    # 1-p(n)>= (1-p(n-1))*(1-h/r) exact integer inequality
                    assert r**n-best >= (r**(n-1)-prec[n-1,t])*(r-h),(E,r,n,t,'width')
                    width+=1
                    if best > 0 and prec[n-1,t] < r**(n-1): active_width+=1
    print('E=',E,'r=',r,'n<=',maxn,'h=',h,'colour/config/tol cases=',calls,'site_formula_checks=',minsite,'width_checks=',width,'nonvacuous_width_checks=',active_width,flush=True)

# finite nonconvex sets, repetitions, all deletions through tolerance 2,
# exact success against E, including line and a nonextreme centre.
audit(((0,0),),2,8,1)
audit(((0,0),(2,0),(5,0)),3,7,2)
audit(((0,0),(1,0),(0,1)),4,5,3)
audit(((0,0),(2,0),(2,2),(0,2)),3,6,4)
audit(((0,0),(2,0),(2,2),(0,2),(1,1)),5,4,3)

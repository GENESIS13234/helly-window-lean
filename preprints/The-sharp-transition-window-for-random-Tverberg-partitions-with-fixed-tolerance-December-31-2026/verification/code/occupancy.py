if not __debug__:
    raise SystemExit("Enable assertions before running this file.")

"""Independent exact checks. No import of supplied script; all arithmetic geometric/integer."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from math import factorial, comb

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def hull(points):
    p=sorted(set(points))
    if len(p)<=2: return p
    def part(xs):
        out=[]
        for x in xs:
            while len(out)>1 and orient(out[-2],out[-1],x)<=0: out.pop()
            out.append(x)
        return out
    return part(p)[:-1]+part(reversed(p))[:-1]

def inside(p,H):
    if not H: return False
    if len(H)==1:return p==H[0]
    if len(H)==2:
        a,b=H
        return orient(a,b,p)==0 and all(min(a[i],b[i])<=p[i]<=max(a[i],b[i]) for i in range(2))
    return all(orient(a,b,p)>=0 for a,b in zip(H,H[1:]+H[:1]))

def direct_depth(P,E,word,r):
    # Implement actual intersection with finite E using independent geometric hull and all deletions.
    n=len(P)
    for k in range(n+1):
        for deleted in combinations(range(n),k):
            groups=[[] for _ in range(r)]
            for j,c in enumerate(word):
                if j not in deleted: groups[c].append(P[j])
            H=list(map(hull,groups))
            if not any(all(inside(p,h) for h in H) for p in E):
                return k
    raise AssertionError

def occupancy_bound(P,word,r):
    return sum(min(sum(x==z and c==j for x,c in zip(P,word)) for j in range(r)) for z in set(P))

def witnesses():
    cases=[
       (((0,0),)*7, ((0,0),), (2,3)),
       (((0,0),)*3+((3,0),)*4,((0,0),(3,0)), (2,3)),
       (((0,0),)*2+((3,0),)*3+((1,3),)*2, ((0,0),(3,0),(1,3)), (2,3)),
       (((0,0),(2,0),(2,2),(0,2))*2, ((0,0),(2,0),(2,2),(0,2)), (2,3)),
    ]
    total=0
    for P,E,rs in cases:
        for r in rs:
            hist=Counter()
            for w in product(range(r),repeat=len(P)):
                k=direct_depth(P,E,w,r)
                assert k==occupancy_bound(P,w,r), (P,w,k)
                hist[k]+=1
                total+=1
            print("site",len(E),"r",r,"hist",sorted(hist.items()))
    # Negative control: non-witness geometry (crossing diagonals in continuous-like finite E).
    P=((0,0),(2,2),(0,2),(2,0)); E=P+((1,1),); w=(0,0,1,1)
    assert occupancy_bound(P,w,2)==0 and direct_depth(P,E,w,2)==1
    print("site exact cases",total,"negative-control passed")

def compositions(n,r):
    if r==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,r-1):yield (i,)+rest

def multinomial():
    tested=0; strict=0
    for r in range(2,5):
        for n in range(1,15):
            allcounts=[(x,factorial(n)//__import__('math').prod(factorial(a) for a in x))
                       for x in compositions(n,r)]
            for ks in product(range(3),repeat=r):
                event=sum(q for x,q in allcounts if all(a>k for a,k in zip(x,ks)))
                marg=[sum(comb(n,j)*(r-1)**(n-j) for j in range(k+1,n+1)) for k in ks]
                lhs=event*(r**n)**(r-1); rhs=__import__('math').prod(marg)
                assert lhs <= rhs,(r,n,ks,lhs,rhs)
                strict+=lhs<rhs;tested+=1
    # Two colours, one label: marginal exceedance is 1/2, joint event impossible.
    print("multinomial negative association",tested,"strict inequalities",strict)

def line_depth(P,w,r):
    # Find minimum deletion by separating hulls with a cut strictly in a gap,
    # or emptying one colour. Multiple equal labels stay indivisible geometrically.
    counts=Counter(w)
    best=min(counts[c] for c in range(r))
    for cut in sorted(set(x[0] for x in P))[:-1]:
        for a,b in product(range(r),repeat=2):
            if a!=b:
                best=min(best,sum((c==a and p[0]<=cut) or (c==b and p[0]>cut)
                                  for p,c in zip(P,w)))
    return best

def check_line_width():
    checked=0; compared=0; nontrivial=0
    E=((0,0),(1,0),(2,0))
    P=((0,0),(2,0),(1,0),(0,0),(2,0),(1,0),(0,0),(2,0))
    # Finite discrete E: common intersection of intervals has endpoint in E because all input in E.
    old={}
    for n in range(1,9):
        Pn=P[:n];hist=Counter()
        for w in product(range(3),repeat=n):
            dep=line_depth(Pn,w,3)
            if n<=7:
                assert dep==direct_depth(Pn,E,w,3)
                checked+=1
            hist[dep]+=1
        for t in range(3):
            f=Fraction(sum(z for k,z in hist.items() if k<=t),3**n)
            for n0,g in old.get(t,[]):
                assert f<=g and f>=g*Fraction(1,3)**(n-n0),(n,n0,t,f,g)
                nontrivial+=g<1
                compared+=1
            old.setdefault(t,[]).append((n,f))
    print("repeated discrete-line direct deletion",checked,"append inequalities",compared,"nontrivial old failure",nontrivial)

def budget_negative_control():
    # Correct equalization vs intentionally wrong no-budget-shift formula at t>0.
    from math import log
    h,t,m=3,2,1000
    budgets=(2,0,0)
    b=[1/h+(k-t/h)*log(m)/m for k in budgets]
    correct=[k*log(m)-m*x for k,x in zip(budgets,b)]
    wrong=[k*log(m)-m/h for k in budgets]
    assert max(correct)-min(correct)<1e-12
    assert max(wrong)-min(wrong)>13
    print("unequal/omitted shift negative control passed; log-spread",max(wrong)-min(wrong))

if __name__=='__main__':
    witnesses();multinomial();check_line_width();budget_negative_control()
    print("Independent exact checks PASS; not general theorem certification.")

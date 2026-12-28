"""Exhaust the four-generated semigroups with n_4 <= LIMIT.

Usage: python finite.py 42
Fibre enumeration, Apéry weights, minimal elements and socles follow
the original NS25Sharp/checks/check_short_proof.py. The tag assignment,
two-rectangle theorem and both finite tests are checked independently here.
"""
import sys, itertools, heapq, json
from math import gcd
from collections import Counter

def facts(d, g):
    out = []
    def rec(i, r, p):
        if i == len(g) - 1:
            if r % g[i] == 0: out.append(tuple(p + [r // g[i]]))
            return
        for k in range(r // g[i] + 1): rec(i + 1, r - k * g[i], p + [k])
    rec(0, d, [])
    return out

def comps(F):
    cs = []
    for f in F:
        new = ([f], {i for i, v in enumerate(f) if v}); rest = []
        for c in cs:
            if c[1] & new[1]: new = (c[0] + new[0], c[1] | new[1])
            else: rest.append(c)
        cs = rest + [new]
    return cs

def invariants(g):
    m = g[0]; D = [10**9] * m; D[0] = 0; h = [0]
    while h:
        w = heapq.heappop(h)
        if w > D[w % m]: continue
        for x in g[1:]:
            if w + x < D[(w + x) % m]: D[(w + x) % m] = w + x; heapq.heappush(h, w + x)
    inS = lambda n: n >= 0 and n >= D[n % m]
    t = sum(1 for w in D if w and all(inS(w - m + x) for x in g))
    B = {}
    for d in {w + x for w in D for x in g[1:]}:   # contains every Betti degree
        c = comps(facts(d, g))
        if len(c) > 1: B[d] = c
    return t, B

div = lambda u, v: all(a <= b for a, b in zip(u, v))
def mingens(M):
    M = set(M); return [u for u in M if not any(v != u and div(v, u) for v in M)]
def standard(I):
    box = [min(u[i] for u in I if u[i] and sum(e > 0 for e in u) == 1) for i in range(3)]
    return {p for p in itertools.product(*map(range, box)) if not any(div(u, p) for u in I)}
def socles(st):
    up = lambda p, i: tuple(e + (i == j) for j, e in enumerate(p))
    return [p for p in st if not any(up(p, i) in st for i in range(3))]

def ok(g):
    return gcd(gcd(g[0], g[1]), gcd(g[2], g[3])) == 1 and not any(facts(g[i], g[:i]) for i in range(1, 4))

V=set(range(4))
counts=Counter()
examples={}
def need(ok, label, *evidence):
    if not ok:
        raise ValueError((g, label, evidence))

def unused(G, st, soc):
    tags = {(d,u) for u in G for d in (0,1) if (u[0] if d == 0 else u[1] and u[2])}
    q = sum(all(u) for u in G)
    need(len(tags)+2==len(G)+q, 'tag count')
    available=tags.copy()
    for i,j,k in soc:
        h=next(z for z in range(k+1) if (i+1,j,z) not in st and (i,j+1,z) not in st)
        d=int(h>0 and (i+1,j,h-1) not in st)
        m=(i+(d==0),j+(d==1),h)
        t=(d,min(u for u in G if div(u,m)))
        need(t in available, 'invalid or repeated tag', t)
        available.remove(t)
    return q,len(available)

def verify(w,order,d=None,branch='monomial'):
    project=lambda f:tuple(f[i] for i in order)
    if d is not None:
        C=B[d]
        X=next(fs for fs,s in C if order[0] in s)[0]
        a=project(X)[0]
        need(project(X)==(a,0,0),'leading power')
        Y=next(fs for fs,s in C if order[0] not in s)
        _,b,c=project(next(u for u in Y if u[order[1]] and (u[order[2]] or len(C[1][1]|C[0][1])==2)))
    G=[]
    for e,C in B.items():
        if d==e: continue
        for fs,s in C:
            if w in s: continue
            reps=[project(u) for u in fs if d is None or u[order[0]]<a]
            need(len(reps)==1,'representative',e,reps)
            G.extend(reps)
    added=[]
    if d is not None:
        added=[(0,b+y,c+z) for r,y,z in G if r]
        G.append((a,0,0))
    I=mingens(G+added)
    W=len(set(I)-set(G))
    st=standard(I)
    soc=socles(st)
    q,U=unused(I,st,soc)
    need(len(st)==g[w] and len(G)==rho and len(I)==rho+W and set(G)<=set(I),'generators')
    need(q+W<=1,'pivot',q,W)
    vals={sum(u[i]*g[order[i]] for i in range(3)) for u in st}
    need(len(vals)==g[w] and len({v%g[w] for v in vals})==g[w],'standard representatives')
    extras={u for u in soc if any(sum(u[i]*g[order[i]] for i in range(3))+g[j] in vals for j in order)}
    N=len(extras)
    need(t+N==len(soc) and rho-1-t==1-q-W+U+N,'gap',W,q,U,N)
    if d is None:
        need(W==N==0,'monomial')
        accept=(q==1 and U==0)
    else:
        need(q==0,'full support')
        top={(y,z) for r,y,z in st if r==a-1}
        target={(y-b,z-c) for r,y,z in st if r==0 and y>=b and z>=c}
        corners={(y,z) for y,z in top if (y+1,z) not in top and (y,z+1) not in top}
        need(extras=={(a-1,y,z) for y,z in corners & target},'extra criterion')
        # Extras and type were counted independently from neighbouring weights.
        accept=False
        if W:
            need(W==1,'one wrap')
            wrap,=set(I)-set(G)
            _,yy,zz=wrap
            orient=1 if yy>b else 2
            need((yy>b and zz==c) or (zz>c and yy==b and c>0),'orientation')
            if branch=='cycle':
                need(orient==2, 'cycle orientation')
            # Orient the unique wrap along y exactly as on page 4.
            x,y,z=order[0],order[orient],order[3-orient]
            wt=tuple(g[i] for i in [w,x,y,z])
            B0,C0=(b,c) if orient==1 else (c,b)
            view=lambda p:p if orient==1 else p[::-1]
            P=wrap[orient]-B0
            I0=sorted((r,*view((i,j))) for r,i,j in I)
            atop={view(pair) for pair in top}
            moved={view(pair) for pair in target}
            H=next(k for k in range(g[w]+1) if (0,k) not in atop)
            L=min(k for r,i,k in I0 if r==i==0)
            D=min(H,L-C0)
            need(0<P and 0<D<=H<=L and C0<L,'bounds')
            need(atop==set(itertools.product(range(P),range(H))),'upper rectangle')
            need(moved==set(itertools.product(range(P),range(D))),'translated rectangle')
            need({view(q) for q in corners}=={(P-1,H-1)},'corner')
            need(extras==({(a-1,*view((P-1,H-1)))} if C0+H<=L else set()),'extra set')
            need(N==int(C0+H<=L) and rho-1-t==U+int(C0+H<=L),'gap by height')
            need((rho==t+1)==(U==0 and L<C0+H),'height iff')
            for r0,i,j in I0:
                if r0==0 and 0<i<B0+P:
                    need(i<B0 and C0<j and H<=j-C0, 'mixed cancellation',wt,i,j)
                    counts['mixed_cancellations']+=1
            if branch=='positive': need(H==D and N==1,'no height loss')
            counts['two_rectangles']+=1
            counts[branch+('_same' if D==H else '_shorter')]+=1
            counts['top_standard_points']+=len(atop)
            counts['translated_points']+=len(moved)
            counts['extra_corners']+=N
            if wt in ((21,15,10,14),(11,8,7,9)):
                key='positive' if wt[0]==21 else 'cycle'
                need((P,H,D,L,C0,N,U,rho,t)==
                     ((2,3,3,3,0,1,0,3,1) if key=='positive' else (2,2,1,2,1,0,0,4,3)),
                     'figure',wt)
                examples[key]=dict(weights=wt,a=a,b=B0,c=C0,p=P,h=H,L=L,second_height=D,
                   N=N,U=U,rho=rho,t=t,top=sorted(atop),translated=sorted(moved),initial=I0)
            accept=(branch=='cycle' and U==0 and L<C0+H)
        need(accept==(branch=='cycle' and W==1 and U==N==0),'old vs new')
    need(accept==(rho==t+1),'test',branch,w)
    counts[branch+'_pivots']+=1
    counts['assigned_tags']+=len(soc)
    counts['gap_checks']+=1

def check():
    loads=[sum(len(C)-1 for C in B.values() if all(i not in s for _,s in C)) for i in V]
    p=[sum(len(C)-1-any(all(f[i] for f in fs) for fs,s in C) for C in B.values()) for i in V]
    need(sum(loads)<=4 and t+1<=rho and (max(p)<2 or t+2<=rho),'bound')
    if t+1==rho:
        counts['equality']+=1
        need(loads==p and sorted(p) in ([0]*4,[0,1,1,1]),'defects')
    for w in V:
        if not loads[w]:
            verify(w,sorted(V-{w}))
    if all(loads):
        counts['positive']+=1
        need(loads==[1]*4 and t+2<=rho,'positive case')
        pairs=[d for d,C in B.items() if all(len(s)==1 for _,s in C)]
        for w in V:
            if len(pairs)==1 and all(w not in s for _,s in B[pairs[0]]): continue
            d,=[e for e,C in B.items() if all(w not in s for _,s in C)]
            for _,s in B[d]:
                if len(s)!=1: continue
                x,=s
                R=next(T for _,T in B[d] if x not in T)
                y=min(R)
                verify(w,(x,y,6-w-x-y),d,'positive')
    elif sorted(loads)==[0,1,1,1] and all(len(C)==2 and all(len(fs)==1 for fs,_ in C)
            and len(C[0][1]|C[1][1])>=3 for C in B.values()):
        D={i for i in V if loads[i]}
        arrow={}
        for d,C in B.items():
            for _,s in C:
                missing=V-C[0][1]-C[1][1]
                if len(s)==len(missing)==1:
                    arrow[next(iter(s))]=(next(iter(missing)),d)
        if set(arrow)==D and {w for w,_ in arrow.values()}==D:
            for x,(w,d) in arrow.items():
                y=arrow[w][0]
                verify(w,(x,y,6-w-x-y),d,'cycle')
            if t+1==rho: counts['cycle_equality']+=1
        else: need(t+1!=rho,'missing cycle')
    elif t+1==rho:
        need(not any(loads),'missing pattern')
        counts['zero_equality']+=1

if __name__=='__main__':
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 42
    for g in itertools.combinations(range(4,limit+1),4):
        if not ok(g): continue
        t,B=invariants(g)
        rho=sum(len(C)-1 for C in B.values())
        counts['semigroups']+=1
        check()
    # The tag illustration is a general Artinian monomial ideal, unrelated to the cuts.
    diagram=[(3,0,0),(2,0,1),(1,2,0),(0,3,0),(0,0,3)]
    st=standard(diagram)
    assert (1,1,2) in socles(st) and (2,1,0) in st and (2,1,1) not in st
    assert (1,2,0) not in st and (1,2,1) not in st
    assert [g0 for g0 in diagram if div(g0,(2,1,1))]==[(2,0,1)]
    examples['tag']=dict(slices=[sorted((i,j) for i,j,k in st if k==h) for h in range(2)],
                         P=[1,1,2],generator=[2,0,1],direction='x')
    print(json.dumps(dict(largest_generator_at_most=limit,counts=counts,examples=examples),indent=2))

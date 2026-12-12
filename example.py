"""Small unramified point-evaluation check, no third-party packages.
The four-wire network counts (x) AND (x) or (x) AND (NOT x).
This exercises interpolation only, not the large recursive packing algorithm.
"""
from itertools import product
from math import prod
import json
from precision_oracle import optimum, uniform

# Coefficients in Z[z]/(z^4+z+1). The modulus is irreducible mod 2.
def c(x):
    return (x,0,0,0)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def neg(a):
    return tuple(-x for x in a)


def sub(a,b):
    return add(a,neg(b))


def mul(a,b):
    w = [0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            w[i+j] += x*y
    for k in (6,5,4):
        w[k-3] -= w[k]
        w[k-4] -= w[k]
    return tuple(w[:4])


def mod(a,bits):
    return tuple(x%(1<<bits) for x in a)


def val(x):
    assert x
    return (x & -x).bit_length()-1


def unit(x):
    h = min(val(t) for t in x if t)
    return h,tuple(t>>h for t in x)


def inv(x,bits):
    y = next(t for t in product((0,1),repeat=4) if mod(mul(t,x),1)==c(1))
    k=1
    while k<bits:
        k=min(2*k,bits)
        y=mod(mul(y,sub(c(2),mul(x,y))),k)
    assert mod(mul(x,y),bits)==c(1)
    return y


def deformation(T,L,bits):
    # W_{xy}(T) depends on y-x only. Both column endpoints equal
    # the corresponding clause bit at zero. The other two rows enforce equality.
    grid=range(-L,L)
    den=prod(-r for r in grid if r)
    loss=val(den)
    inverse=pow(den>>loss,-1,1<<bits)
    weights={}
    for delta in range(-3,4):
        z=c(1)
        for r in grid:
            if r!=delta:
                z=mul(z,sub(T,c(r)))
        assert mod(z,loss)==c(0)
        weights[delta]=mod(tuple((t>>loss)*inverse for t in z),bits)
    out=[c(0),c(0)]
    for a,b in product([0,1],repeat=2):
        X=[a,b,a,b]
        Z=[]
        for i in range(4):
            z=c(0)
            for j in range(4):
                if X[j]:
                    z=add(z,weights[j-i])
            Z.append(z)
        same=add(mul(Z[2],Z[3]),mul(sub(c(1),Z[2]),sub(c(1),Z[3])))
        for j,y in enumerate([Z[1],sub(c(1),Z[1])]):
            out[j]=mod(add(out[j],mul(same,mul(Z[0],y))),bits)
    return out


def test(u):
    L,M,p=1<<(2*u),4,2
    d=M*(2*L-1)
    score=optimum(u,M)
    k=int(score*M*L/u)
    reads=[p+(k>>i) for i in range(u)]
    res=uniform(2*u,d,p,reads)
    assert res['determines']
    nodes=[]
    for i,n in enumerate(res['interpolation_counts']):
        for j in range(n):
            t=((2*j+1)<<i)%(2*L)
            if t>=L:
                t-=2*L
            tag=j//(L>>i)
            assert tag<16
            T=add(c(t), tuple(2*L*((tag>>b)&1) for b in range(4)))
            nodes.append((T,reads[i]))
    assert len(nodes)==d+1 and len(set(x for x,_ in nodes))==d+1
    # F is evaluated before using any Lagrange weights. Only residues are kept.
    ys=[deformation(t,L,P) for t,P in nodes]
    factors=[]
    for j,(t,P) in enumerate(nodes):
        e=0
        num=den=c(1)
        for l,(q,_) in enumerate(nodes):
            if j==l:
                continue
            a,m=unit(neg(q))
            b,n=unit(sub(t,q))
            e+=a-b
            num=mod(mul(num,m),P)
            den=mod(mul(den,n),P)
        assert P+e>=p
        factors.append((e,mod(mul(num,inv(den,P)),P)))
    shift=max(0,-min(e for e,_ in factors))
    results=[]
    for col in [0,1]:
        z=c(0)
        for (e,w),values in zip(factors,ys):
            z=add(z,mul(c(1<<(shift+e)),mul(w,values[col])))
        assert mod(z,shift)==c(0)
        ans=mod(tuple(t>>shift for t in z),p)
        direct=sum(x and (x if col==0 else not x) for x in (0,1))
        assert ans==c(direct)
        results.append(ans[0])
    return dict(u=u,degree_bound=d,scalar_points_per_formula=len(nodes),
                full_interpolation_slots_per_formula=(d+1)*sum(L>>i for i in range(u)),
                level_counts=res['interpolation_counts'],level_bits=reads,
                normalized_cost=str(score),counts=results)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(json.dumps([test(1),test(2)],indent=2,sort_keys=True))

"""Run with python3 -B verify_oracle.py. No downloads. Assertions required."""
from fractions import Fraction as F
from itertools import product
import json
from math import comb
from precision_oracle import by_ball, depth, demand, local, optimum, uniform


def lattice_precision(a,d,reads):
    """Independent coefficient-lattice check via exact DVR elimination modulo 2^b.
    Rows represent coefficients of F(t+Az), multiplied by 2^(max_read-read[t]).
    For the covector that extracts F(0), find how far it can be divided by two
    in the unscaled dual. Precision b exceeds the known diagonal bound.
    """
    L = 1 << a
    D = max(reads)
    b = D + (a+1)*d + 2
    modulus = 1 << b
    basis = [None]*(d+1)
    for t,P in enumerate(reads,-L):
        for k in range(d+1):
            row = [(comb(j,k)*pow(t,j-k) << (D-P+(a+1)*k)) % modulus
                   if j >= k else 0 for j in range(d+1)]
            for col in reversed(range(d+1)):
                if not row[col]:
                    continue
                low = row[col] & -row[col]
                if basis[col] is None or basis[col][col] > low:
                    inv = pow(row[col]//low,-1,modulus)
                    old = basis[col]
                    basis[col] = [v*inv % modulus for v in row]
                    if old is None:
                        break
                    row = old
                q = row[col]//basis[col][col]
                row = [(v-q*x) % modulus for v,x in zip(row,basis[col])]
    return D-(basis[0][0].bit_length()-1)


def grid(a):
    L = 1 << a
    return [depth(t,a) for t in range(-L,L)]


def check_roots(a,roots,scale,reads):
    A = 2 << a
    for t,r in enumerate(reads,-(1 << a)):
        c = scale
        for x in roots:
            y = (t-x) % A
            c += depth(y,a)-depth(x,a)
        assert c >= r


def expand(a,counts):
    L = 1 << a
    return [((2*j+1) << i) % (2*L) for i,n in enumerate(counts) for j in range(n)]


def test(a,d,reads,levels=None):
    actual = lattice_precision(a,d,reads)
    for p in {max(1,actual),actual+1}:
        z = by_ball(a,d,p,reads)
        assert z['guaranteed']==actual and z['determines']==(actual>=p), (a,d,reads,actual,z)
        if actual<p:
            check_roots(a,z['roots'],actual,reads)
        if levels is None:
            continue
        out = uniform(a,d,p,levels)
        assert out['determines']==(actual>=p), (a,d,p,reads,out,actual)
        if actual<p:
            check_roots(a,expand(a,out['witness_counts']),p-1,reads)
        else:
            x = expand(a,out['interpolation_counts'])
            assert len(x)==d+1
            for j,y in enumerate(x):
                extra = sum(depth(t,a)-depth((t-y)%(2<<a),a)
                            for k,t in enumerate(x) if k!=j)
                assert levels[depth(y,a)] + extra >= p


def old_formula(u):
    a=2*u
    for B in range(u, a+1):
        for i in range(u):
            D=1<<(a-i)
            m=B-i
            prior=m*(a+1-i)+sum((D>>j)*j*min(j,m) for j in range(1,a-i+1))
            ours=6*D-(m+3)*(1<<(a+1-B))-m
            assert prior==ours
            yield 1


def run():
    if not __debug__:
        raise RuntimeError('assertions required')
    mixed=full=0
    for reads in product(range(4),repeat=4):
        for d in range(5):
            test(1,d,list(reads))
            mixed+=1
    for a in range(2,6):
        for h in range(40):
            reads=[(j*j*17+(j+5)*(h+3)+(h^j)*23) % 29 for j in range(2<<a)]
            test(a,h%11,reads)
            mixed+=1
    for a,u in [(1,1),(2,1),(2,2),(3,3),(4,2)]:
        val=grid(a)
        for profile in product((0,1,3,7,13),repeat=u):
            reads=[profile[i] if i<u else 0 for i in val]
            for d in [0,1,2,4,7,10]:
                test(a,d,reads,list(profile))
                full+=1
    examples=[]
    for u in [1,2,4,8,16,32,64,128]:
        M=1<<(3*u)
        L=1<<(2*u)
        C=optimum(u,M)
        B=F(u,3)+F(2,9)*(1-F(1,L))
        cap=F(u*(2*L-1),L)/B
        assert cap-F(u*(2*M+2*u+2),M*(1<<(u+1))) <= C <= cap
        k=C*M*L/u
        assert k.denominator==1
        for shift in [0,-1]:
            reads=[1+((int(k)+shift)>>i) for i in range(u)]
            assert (sum(demand(2*u,1,reads))>M*(2*L-1))==(shift==0)
        examples.append(dict(u=u,M_power_of_two=3*u,optimal_millionths=int(C*10**6),
                             cap_millionths=int(cap*10**6)))
    # Precision 2152/1076 and 2153/1077 straddle the exact boundary.
    boundary = [uniform(4,1984,1,r) for r in [[2152,1076],[2153,1077]]]
    assert [x["minimum_missed_degree"] for x in boundary]==[1983,1985]
    assert [x["determines"] for x in boundary]==[False,True]
    assert optimum(2,64)==F(269,64)
    return dict(boundary=boundary,unequal_ball_cases=mixed,uniform_level_cases=full,
                prior_content_identities=sum(sum(old_formula(u)) for u in range(1,33)),
                optimum_examples=examples)


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,indent=2))

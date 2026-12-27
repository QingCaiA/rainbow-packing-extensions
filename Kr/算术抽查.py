from pathlib import Path
from math import comb
def tur(d,n):
    j=n%d
    u=(d-1)*n*n-j*(d-j)
    assert u%(2*d)==0
    return u//(2*d)
def B(r,k,n):
    return comb(n,2)-comb(n-k,2)+tur(r-2,n-k)+1
def threshold(d,k):
    return ((12*d*(d+2)**2+4)*k+4*d*((3*d-5)*(d+2)+1)+d*d+1+7)//8
def check(r,k):
    d=r-2
    n=threshold(d,k)
    assert n<=3*d*r*r*k
    if d==2:assert n<=49*k+6
    assert (n-k)//d>=d+6
    for j in {k,max(1,k-1),1,max(1,k//2)}:
        N=n-k+j
        h=r*j
        assert N>=threshold(d,j)
        assert N>=(d+1)*h
        assert (d-1)*N*N+2*d+d*(3*h*h+(3*d-5)*h)<2*d*B(r,j,N)
        assert B(r,j,N)==B(r,j-1,N-1)+N-1
for r in range(4,204):
    for k in range(1,201):check(r,k)
for d in range(2,52):
    t=0
    for n in range(501):
        assert t==tur(d,n)
        t+=n-n//d
assert B(4,1,55)==784 and B(4,4,55)+1==862
assert B(4,1,7)==16
print('40000 parameter pairs checked for rounded ranges, separation, heredity and core size. 25050 Turan values. These checks are not proof inputs.')


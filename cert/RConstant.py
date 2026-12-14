# Integer certificate for the normalizing constant C=exp(-2 gamma)/8.
from fractions import Fraction as Fr
from math import factorial
N0=1024
H0=sum((Fr(1,i) for i in range(1,N0+1)),Fr(0))
loglo=sum((Fr(2,(2*i+1)*3**(2*i+1)) for i in range(24)),Fr(0))
ghi=H0-10*loglo-Fr(1,2*N0)+Fr(1,12*N0**2)
glo=ghi-Fr(1,120*N0**4)-Fr(10,3**48)
def tay(n,j):
    return sum((Fr((-2*n)**u,factorial(u)) for u in range(j+1)),Fr(0))/8
assert Fr(39404593960898,10**15)<tay(ghi,25)<tay(glo,24)<Fr(39404593960900,10**15)


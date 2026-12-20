"""Rational outward bounds for constants in the cubic tail proof."""
from fractions import Fraction as F

def log_bounds(n):
    # Use 2 atanh((n-1)/(n+1)), bounding the omitted positive tail geometrically.
    n=F(n)
    assert 1<=n<=30
    z=(n-1)/(n+1)
    s=2*sum(z**(2*i+1)/(2*i+1) for i in range(128))
    return s,s+2*z**257/(257*(1-z*z))

a,b=log_bounds(2)
c,d=log_bounds(3)
f,g=log_bounds(5)
l,h=log_bounds(10)
assert F('.69')<a<b<F('.694') and d<F('1.099')
assert a/2+c/3+f/5-(d+h)/30>F('.92')
assert 69<30*l<30*h<F('69.08')
assert F('2.646')**2>7
assert F('1.4')*30**10*7**4*F('2.646')*b*d<401*10**16
assert log_bounds(F('2.225'))[1]+30*h<70
assert F('4.01')*10**18*F('69.08')**5*70<F('.445')*10**30
s=14*10**27
assert s*(log_bounds(F('1.4'))[0]+28*l-1)-6*70-2*b>F('.89')*10**30
assert (5*(1+70)+10**15*70+6*70+2*b)<10**28
assert log_bounds(30)[0]+log_bounds(23)[0]+c>7
assert set(n-n//2-n//3-n//5+n//30 for n in range(30))=={0,1}
print("Rational constant bounds passed")

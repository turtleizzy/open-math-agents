"""Replay the explicit two curves on the signed pair sum 205."""
from fractions import Fraction
from math import gcd

d = 205
D = d*(d**3 - 456)
w = Fraction(-2178726913,455731605)
Y = Fraction(28553607462157343,679495823055)
x = Fraction(95070894951027240029,199017612877811200)
y = Fraction(-54272284311075944029,199017612877811200)
z = Fraction(-88912407595307,199344537920)
assert Y**2 == D + 8*d*w**3
assert gcd(w.numerator,D) == 1 and w.numerator%2 and w.denominator%2
assert w.denominator%9 == 0 and w.denominator%27 != 0
assert x+y == d and x**3+y**3+z**3 == 114
U, V = -12*d*z, 36*d**2*(x-y)
assert V**2 == U**3 - 432*d*d*D and U.denominator>1
print('Mordell point:',U,V)

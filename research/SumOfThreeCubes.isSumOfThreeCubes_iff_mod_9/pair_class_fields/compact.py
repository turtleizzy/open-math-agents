"""Exact compact seed for the whole-fiber obstruction at 114."""
from math import gcd

j = -16
H = 57 - j**3
A = 57 * (57 - 2*j**3)
B = 114*j * (114 - j**3)
L = -2105
P, Q = 243135567561, 354576881
d = L*Q**2
Y = L*P*Q
root = 203544374725677030919

assert (H,A,B) == (4153,470193,-7679040)
assert L*(P**2 - A*Q**2) == B
assert Y**2 == A*d**2 + B*d
assert d == -264650629356043578905
assert gcd(d,114) == 1 and d%3 == 1
assert gcd(H,d*(d-2*j)) == 1
assert gcd(57+j**3,114-j*j*d) == 1
assert (root**3-114)%d == 0
print('signed pair sum:',d)
print('cube root of 114 modulo the entire signed pair sum:',root)

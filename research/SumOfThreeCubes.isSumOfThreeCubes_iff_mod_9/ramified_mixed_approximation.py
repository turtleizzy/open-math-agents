"""Find a Pell exponent giving actual outputs congruent to 114 at powers of 3 and 7."""
from math import gcd

u, d, J = 16241912, 3223685, 6483483
a, h = J - d, J - 2*d
N = a*h
P = 112912302464868354504355115398318562833912186085
Q = 329089582757717065374549333391887205202274
D = d*(u*u - 3*d*u + 9*d*d)
C = 114 - D
v0, r0 = J + 3*d, J


def multiply(U, V, modulus):
    p, q = U
    b, c = V
    return (p*b + N*q*c) % modulus, (p*c + b*q) % modulus


def unit_power(exponent, modulus):
    result = (1, 0)
    unit = (P % modulus, Q % modulus)
    while exponent:
        if exponent % 2:
            result = multiply(result, unit, modulus)
        unit = multiply(unit, unit, modulus)
        exponent //= 2
    return result


def w_residue(t, modulus):
    p, q = unit_power(24*t, modulus)
    r = (a*q*v0 + p*r0) % modulus
    return ((r + h)*pow(2, -1, modulus)) % modulus


def find_digit(t, period, prime, test):
    for digit in range(prime):
        candidate = t + digit*period
        if test(candidate):
            return candidate
    raise ArithmeticError("A residue digit failed to lift")


def exponent_three(precision):
    t, period = 0, 1
    for j in range(4, precision):
        modulus = 3**(j+1)
        t = find_digit(t, period, 3, lambda k: (w_residue(k, modulus)**3 - C) % modulus == 0)
        period *= 3
    return t, period


def exponent_seven(precision):
    z = 1
    for j in range(1, precision):
        modulus = 7**(j+1)
        z = find_digit(z, 7**j, 7, lambda root: (root**3 - C//343) % modulus == 0)
    target = 7*z
    t, period = 0, 1
    for j in range(precision):
        modulus = 7**(j+1)
        t = find_digit(t, period, 7, lambda k: (w_residue(k, modulus) - target) % modulus == 0)
        period *= 7
    return t, period


def approximate(A, B):
    if min(A, B) < 1:
        raise ValueError("The two precisions must be positive.")
    t3, m3 = exponent_three(A)
    t7, m7 = exponent_seven(B)
    t = t3 + m3*((t7-t3)*pow(m3, -1, m7) % m7)
    for modulus in (3**A, 7**B):
        assert (w_residue(t, modulus)**3 - C) % modulus == 0
    return t, m3*m7


if __name__ == "__main__":
    assert (2*u-3*d)**2+47*d*d==24*J*J
    assert P*P-N*Q*Q==1 and gcd(u+3*d, 6*d-u)==1
    assert h%49==0 and C%343==0 and C//343%7==1
    assert unit_power(24, 7)[1] and unit_power(24, 27)[1]%9==0 and unit_power(24, 27)[1]%27
    assert v0%9==6 and ((r0+h)//2)**3%81==C%81
    for A, B in ((4, 2), (8, 8), (16, 16), (32, 32)):
        t, period = approximate(A, B)
        print(f'3^{A} and 7^{B}: t={t} (mod {period}); use the Pell exponent 24t.')

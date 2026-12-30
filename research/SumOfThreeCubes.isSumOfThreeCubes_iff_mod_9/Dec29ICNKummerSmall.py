"""Finite auxiliary-prime check for the Kummer construction.

Run with standard Python 3.8 or later. No imports, input files or search bounds
other than the four witness pairs and primes from 5 through 157.
"""


def witness(p, n, v, b):
    level = n * b**3 % p
    h = (level + 2 - (v + 1)**3) * pow(3 * v, -1, p) % p
    aux = h*h + h + 1
    ratio = h * aux - v * ((v + 1)**2 + 2*h)
    den = (v*h + v + 1)*ratio + 3*v*aux
    x = ((h**3*v + 2*h*h*v - 3*h*h - 4*h*v*v - 3*h*v - 3*h
          - v**4 - 4*v**3 - 6*v*v - 3)*ratio
         + 3*v*(-h*h*v - h*h - h*v*v + 3*h*v - 2*h
                + 2*v**3 + 4*v*v + 2*v - 3))
    y = 9*v*level - x
    z = 3*level*ratio
    if (x**3 + y**3 + z**3 - level * (3*den)**3) % p:
        raise ArithmeticError((p, n, v, b))
    return den * x * y * (x**6 + x**3*y**3 + y**6) % p != 0


def run():
    pairs = [(-3, -4), (4, 2), (-4, 1), (-4, 2)]
    counts = [0] * len(pairs)
    for p in range(5, 160):
        if any(p % k == 0 for k in range(2, p)):
            continue
        for n in range(p):
            for j, (v, b) in enumerate(pairs):
                if witness(p, n, v, b):
                    counts[j] += 1
                    break
            else:
                raise AssertionError((p, n))
    print(sum(counts), counts)


if __name__ == "__main__":
    run()

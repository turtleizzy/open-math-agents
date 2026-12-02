"""Verify the odd-prime squareclass sieve for the inverse-tangent quartic at A/3.

Use Python 3.10+ and the standard library. The field data come from fields.gp.
A bit vector comprises three blocks: 16 cubic-field bits and 28 sextic-field
bits per block. The index of a block is the distinguished coordinate in a line.
"""
import argparse
import itertools
import json
import subprocess
from pathlib import Path

A = (-36, 19, 35)
N = 114
GENERATORS = json.loads(Path(__file__).with_name("generators.json").read_text())
CUBIC, SEXTIC = GENERATORS["cubic"], GENERATORS["sextic"]
BLOCK = len(CUBIC) + len(SEXTIC)
DIM = 3 * BLOCK
assert (len(CUBIC), len(SEXTIC), DIM) == (16, 28, 132)


class Equations:
    """Row echelon form over F_2. Rows and vectors are Python integers."""

    def __init__(self, rows=None):
        self.rows = {} if rows is None else rows.copy()

    def add(self, row, bit):
        while row:
            pivot = row.bit_length() - 1
            if pivot not in self.rows:
                self.rows[pivot] = row, bit
                return
            other, value = self.rows[pivot]
            row ^= other
            bit ^= value
        assert bit == 0, "inconsistent affine system"

    def origin_basis(self):
        origin, basis = 0, []
        for k in range(DIM):
            if k not in self.rows:
                basis.append(1 << k)
            else:
                row, bit = self.rows[k]
                origin |= (((row & origin).bit_count() % 2) ^ bit) << k
                basis = [v | (((row & v).bit_count() % 2) << k) for v in basis]
        return origin, basis


def linear_span(words):
    span, pivots = [0], {}
    for word in words:
        while word and word.bit_length() in pivots:
            word ^= pivots[word.bit_length()]
        if word:
            pivots[word.bit_length()] = word
            span += [v ^ word for v in span]
    return span


def parity_image(vector, masks):
    return sum(((vector & mask).bit_count() % 2) << k for k, mask in enumerate(masks))


def all_images(vectors, masks):
    """Evaluate a binary matrix on many vectors, eight input bits at a time."""
    result = [0] * len(vectors)
    for shift in range(0, DIM, 8):
        table = [0]
        for j in range(shift, shift + 8):
            column = parity_image(1 << j, masks)
            table += [v ^ column for v in table]
        result = [y ^ table[(x >> shift) & 255] for x, y in zip(vectors, result)]
    return result


def tritangent_equations(p, system):
    """Evaluate the 45 product identities at one completely split good prime."""
    zeta = next(z for z in range(2, p) if (z*z + z + 1) % p == 0)
    alpha = next(a for a in range(p) if (a**3 - N) % p == 0)
    zetas = [1, zeta, zeta*zeta % p]
    roots = [alpha*z % p for z in zetas]

    def character(value):
        assert value % p
        return int(pow(value % p, (p-1)//2, p) != 1)

    def make_mask(values):
        return sum(character(v) << k for k, v in enumerate(values))

    def evaluate(g, a):
        return g[0] + a*(g[1] + a*g[2])

    cubic = [make_mask(evaluate(g, a) for g in CUBIC) for a in roots]
    sextic = [[0] + [make_mask(g[0]*(evaluate(g[1:4], a) + z*evaluate(g[4:], a))
                               for g in SEXTIC) for z in zetas[1:]] for a in roots]

    def line(i, t, e):
        mask = cubic[t] if e == 0 else sextic[t][e] << len(CUBIC)
        return mask << (i*BLOCK)

    def impose(lines, value):
        x, y, z = lines
        system.add(x ^ y ^ z, character(value))

    for i, j in itertools.product(range(3), repeat=2):
        impose([line(i, j, e) for e in range(3)], -3*(A[i] - 3*roots[j]))
        impose([line(i, t, j) for t in range(3)], 3*(A[(i+1)%3] + zetas[j]*A[(i+2)%3]))
    for u, v, t in itertools.product(range(3), repeat=3):
        exponents = [0, u, v]
        lines = [line(i, (t-exponents[i]) % 3, (exponents[(i+2)%3]-exponents[(i+1)%3]) % 3)
                 for i in range(3)]
        impose(lines, sum(zetas[e]*a for e, a in zip(exponents, A)) - 3*roots[t])


def valuation(x, p):
    if x == 0:
        return 10**6
    order = 0
    while x % p == 0:
        x //= p
        order += 1
    return order


def lift_root(r, f, derivative, p):
    """Precision p^6 more than suffices for generator valuations (at most three)."""
    for k in range(1, 6):
        m = p**k
        r += m*((-f(r)//m) * pow(derivative(r), -1, p) % p)
    assert f(r) % (p**6) == 0
    return r


def squareclass_data(p):
    """Images of field generators, and linear forms on rational directions.

    For p=17 we work in the unramified quadratic extension with basis 1,zeta.
    For the other primes both coordinates of a field element are (value,0).
    """
    roots = [lift_root(a, lambda x: x**3-N, lambda x: 3*x*x, p)
             for a in range(p) if (a**3-N) % p == 0]
    split = len(roots) == 3
    if split:
        z = next(k for k in range(2, p) if (k*k+k+1) % p == 0)
        z = lift_root(z, lambda x: x*x+x+1, lambda x: 2*x+1, p)
        zetas = [(1, 0), (z, 0), (-1-z, 0)]
        alphas = [(a, 0) for a in roots]
    else:
        assert p == 17 and len(roots) == 1
        zetas = [(1, 0), (0, 1), (-1, -1)]
        alphas = [(roots[0]*x, roots[0]*y) for x, y in zetas]

    def add(a, b):
        return a[0]+b[0], a[1]+b[1]

    def mul(a, b):
        x, y = a
        s, t = b
        return x*s - y*t, x*t + y*s - y*t

    def scale(c, a):
        return c*a[0], c*a[1]

    def eval3(g, a):
        return add((g[0], 0), mul(a, add((g[1], 0), scale(g[2], a))))

    def tag(a, quadratic):
        x, y = a
        k = min(valuation(x, p), valuation(y, p))
        assert k < 6
        x, y = x//(p**k), y//(p**k)
        unit = x*x-x*y+y*y if quadratic else x
        assert unit % p
        return (k % 2) + 2*(pow(unit % p, (p-1)//2, p) != 1)

    masks, lines, rational_sign = [], [], 0
    for i, t, e in itertools.product(range(3), repeat=3):
        if not split and (e == 2 or e == 0 and t == 2):
            continue
        quadratic = not split and (t != 0 or e != 0)
        a, z = alphas[t], zetas[e]
        if e == 0:
            offset = i*BLOCK
            tags = [tag(eval3(g, a), quadratic) for g in CUBIC]
        else:
            offset = i*BLOCK + len(CUBIC)
            tags = [tag(add(eval3(g[1:4], a), mul(z, eval3(g[4:], a))), quadratic)
                    ^ tag((g[0], 0), quadratic) for g in SEXTIC]
        for j in range(2):
            masks.append(sum(((val >> j) & 1) << (offset+k) for k, val in enumerate(tags)))
        j, k = (i+1) % 3, (i+2) % 3
        coeff = [(0, 0)] * 3
        coeff[i] = add((A[j], 0), scale(A[k], z))
        coeff[j] = add(scale(3, a), (-A[i], 0))
        coeff[k] = mul(z, coeff[j])
        if not quadratic:
            rational_sign |= 2 << (2*len(lines))
        lines.append(([(x % p, y % p) for x, y in coeff], quadratic))

    def observations(t, l, f):
        fixed, value = 0, 0
        for k, (row, quadratic) in enumerate(lines):
            pair = tuple(sum(v*b[j] for v, b in zip(t, row)) % p for j in range(2))
            if pair != (0, 0):
                fixed |= 3 << (2*k)
                value |= tag(pair, quadratic) << (2*k)
        all_valuations = ((1 << (2*len(lines)))-1)//3
        h = l or 3*f % p
        choices = [tag((h, 0), False)] if h else range(4)
        for bit in choices:
            denominator = (all_valuations if bit & 1 else 0) | (rational_sign if bit & 2 else 0)
            yield fixed, (value ^ denominator) & fixed

    return masks, observations


def allowed(p, possible, observations):
    squares = [x*x % p for x in range(p)]
    cubes = [x**3 % p for x in range(p)]
    directions = itertools.chain(((1,y,z) for y in range(p) for z in range(p)),
                                 ((0,1,z) for z in range(p)), [(0,0,1)])
    remaining, accepted = set(possible), set()
    for x,y,z in directions:
        l = (A[0]**2*x + A[1]**2*y + A[2]**2*z) % p
        m = (A[0]*squares[x] + A[1]*squares[y] + A[2]*squares[z]) % p
        f = (cubes[x] + cubes[y] + cubes[z]) % p
        if (4*l*f - 3*m*m) % p:
            continue
        for mask, bits in observations((x,y,z), l, f):
            matches = {v for v in remaining if v & mask == bits}
            accepted.update(matches)
            remaining.difference_update(matches)
    return accepted


def check_local_points():
    witnesses = [(2,(1,2,2),1), (3,(1,0,0),1), (5,(1,0,1),0),
                 (7,(1,1,3),1), (11,(1,0,7),0), (13,(1,1,0),0),
                 (17,(1,0,2),0), (19,(1,1,8),0), (23,(1,2,4),0),
                 (29,(1,0,6),0), (31,(1,1,20),0), (199,(1,2,83),0),
                 (307,(1,3,293),0), (2341,(1,0,12),0)]
    for p, t, i in witnesses:
        l = sum(a*a*x for a,x in zip(A,t))
        b = sum(a*x*x for a,x in zip(A,t))
        f = sum(x**3 for x in t)
        value = 3*b*b - 4*l*f
        derivative = 12*b*A[i]*t[i] - 4*A[i]**2*f - 12*l*t[i]**2
        assert derivative and valuation(value,p) > 2*valuation(derivative,p)


def main():
    check_local_points()
    options = argparse.ArgumentParser()
    options.add_argument("--gp", help="PARI/GP 2.15.4 executable to certify and compare both field bases")
    gp = options.parse_args().gp
    if gp:
        script = Path(__file__).with_name("fields.gp")
        result = subprocess.run([gp, "-fq", str(script)], check=True, text=True, capture_output=True)
        assert "error" not in result.stderr.lower() and "***   at" not in result.stderr.lower()
        assert [json.loads(line) for line in result.stdout.splitlines()] == [CUBIC, SEXTIC]
        print("Both class groups and the stored field generators agree with PARI/GP.")
    system = Equations()
    for p in (61,181,211,229,313,367,409,457):
        tritangent_equations(p, system)
    origin, basis = system.origin_basis()
    assert len(basis) == 27
    masks, observations = squareclass_data(199)
    image = parity_image(origin, masks)
    space = [v ^ image for v in linear_span(parity_image(b, masks) for b in basis)]
    accepted = allowed(199, space, observations)
    assert (len(space), len(accepted)) == (4096, 34)
    candidates = []
    for v in accepted:
        restricted = Equations(system.rows)
        for k, mask in enumerate(masks):
            restricted.add(mask, (v >> k) & 1)
        point, directions = restricted.origin_basis()
        candidates.extend(point ^ g for g in linear_span(directions))
    assert len(candidates) == 1114112
    for p, expected in [(307, 9248), (2341, 128), (17, 4)]:
        masks, observations = squareclass_data(p)
        images = all_images(candidates, masks)
        local = allowed(p, set(images), observations)
        candidates = [x for x, y in zip(candidates, images) if y in local]
        assert len(candidates) == expected
        print(f"{p} leaves {expected} global classes.")
    middle = sorted(set((v >> BLOCK) % (1 << len(CUBIC)) for v in candidates))
    assert middle == [9, 11]
    assert [CUBIC[i] for i in (0,1,3)] == [[-1,0,0],[61561,-13758,219],[3,0,0]]
    print("The middle cubic coordinate is either -3 or -3 times the fundamental unit.")


if __name__ == "__main__":
    main()

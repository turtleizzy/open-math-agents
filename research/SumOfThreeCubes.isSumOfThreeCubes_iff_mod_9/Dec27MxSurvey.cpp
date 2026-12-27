// Intermediate Hesse points only. Every recorded denominator exceeds one.
// g++ -O3 -std=c++20 Dec27MxSurvey.cpp -o /tmp/mxsurvey
// /tmp/mxsurvey > /tmp/points.tsv
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Int = long long;
using Wide = __int128;

constexpr Int height = 13000;
constexpr Int limit = 20000;
constexpr Int bound = height * height;

template <class T> T cube(T x) {
    return x * x * x;
}

Int norm(Int x, Int y) {
    return x * x - x * y + y * y;
}

struct Row {
    Int d = 0, e = 0, a = 0, b = 0, i = 0, j = 0, y = 0;
};

std::vector<Row> points(limit + 1);

// Multiply (i + j omega) by (a + b omega)^3, with omega^2 + omega + 1 = 0.
std::pair<Int, Int> product(Int a, Int b, Int i, Int j) {
    Int A = cube(a) + cube(b) - 3 * a * b * b;
    Int C = 3 * a * b * (a - b);
    return {A * i - C * j, C * i + (A - C) * j};
}

void record(Int a, Int b, Int i, Int j, Int e, Int h) {
    auto [p, q] = product(a, b, i, j);
    Int s = p + q;
    Int S = std::abs(s * h);
    // Floating point selects a starting index only. All tests use integers.
    Int z = std::llround(std::cbrt(static_cast<double>(S)));
    while (cube(z) > S) --z;
    while (cube(z + 1) <= S) ++z;
    if (cube(z) < S - limit && cube(z + 1) > S + limit) return;
    if (std::gcd(e, s) != 1) return;
    while (cube(z - 1) >= S - limit) --z;
    while (cube(z) < S - limit) ++z;
    for (; cube(z) <= S + limit; ++z) {
        Int delta = cube(z) - S;
        if (delta == 0) continue;
        Int n = std::abs(delta);
        Int sign = (delta < 0 ? 1 : -1) * (s > 0 ? 1 : -1);
        assert(n > 0 && n <= limit);
        auto &r = points.at(n);
        Int d = e * h;
        if (r.d == 0 || r.d > d || (r.d == d && r.e > e))
            r = {d, e, a, b, sign * i, sign * j, delta > 0 ? z : -z};
    }
}

int main() {
    for (Int a = 2; 3 * a * a <= 4 * bound; ++a) {
        for (Int b = 1; 2 * b <= a; ++b) {
            Int e = norm(a, b);
            if (e > bound || e % 3 == 0 || std::gcd(a, b) != 1) continue;
            Int H = bound / e;
            Int T = 1 + static_cast<Int>(std::sqrt(4 * H / 3));
            assert(3 * T * T > 4 * H);
            for (Int i = 0; i <= T; ++i) {
                for (Int j = i == 0 ? 1 : -T; j <= T; ++j) {
                    Int h = norm(i, j);
                    if (h <= H) record(a, b, i, j, e, h);
                }
            }
        }
    }
    Int count = 0;
    std::cout << "n\td\te\ta\tb\ti\tj\ty\tp\tq\n";
    for (Int n = 1; n <= limit; ++n) {
        const auto &[d, e, a, b, i, j, y] = points[n];
        if (!d) {
            if (n % 9 != 4 && n % 9 != 5) std::cerr << "unfilled " << n << '\n';
            continue;
        }
        auto [p, q] = product(a, b, i, j);
        assert(n % 9 != 4 && n % 9 != 5 && e > 1 && e == norm(a, b));
        assert(std::gcd(e, p) == 1 && std::gcd(e, q) == 1);
        assert(norm(i, j) * (p + q) + cube(y) == n);
        assert(Wide(p) * p - Wide(p) * q + Wide(q) * q == Wide(d) * e * e);
        assert(cube(Wide(p)) + cube(Wide(q)) + cube(Wide(e) * y) == n * cube(Wide(e)));
        std::cout << n << '\t' << d << '\t' << e << '\t' << a << '\t' << b << '\t'
                  << i << '\t' << j << '\t' << y << '\t' << p << '\t' << q << '\n';
        ++count;
    }
    std::cerr << "recorded " << count << '\n';
}

// Exhaustive polynomial-identity check in F_7[t]. Compile with g++ -std=c++17 -O2.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>

using Poly = std::array<int, 28>;  // All products below have degree <= 27.
using Values = std::array<int, 7>;

int mod(int x) { return (x % 7 + 7) % 7; }
int inv(int x) {
    constexpr int inverse[] = {0, 1, 4, 5, 2, 3, 6};
    assert(mod(x) != 0);
    return inverse[mod(x)];
}
int power7(int k) {
    int result = 1;
    while (k-- > 0) result *= 7;
    return result;
}
Poly digits(int index, int length) {
    Poly p{};
    for (int i = 0; i < length; ++i) {
        p[i] = index % 7;
        index /= 7;
    }
    return p;
}
int degree(const Poly& p) {
    for (int i = int(p.size()) - 1; i >= 0; --i)
        if (p[i] != 0) return i;
    return -1;
}
Poly add(Poly a, const Poly& b, int multiplier = 1) {
    for (size_t i = 0; i < a.size(); ++i) a[i] = mod(a[i] + multiplier * b[i]);
    return a;
}
Poly product(const Poly& a, const Poly& b) {
    Poly p{};
    const int da = degree(a), db = degree(b);
    assert(da + db < int(p.size()));
    for (int i = 0; i <= da; ++i)
        for (int j = 0; j <= db; ++j) p[i+j] += a[i]*b[j];
    for (int& x : p) x = mod(x);
    return p;
}
Poly cube(const Poly& a) { return product(product(a, a), a); }
Poly divide(Poly& dividend, const Poly& monic) {
    const int d = degree(monic);
    assert(d >= 1 && monic[d] == 1);
    Poly quotient{};
    for (int i = degree(dividend); i >= d; --i) {
        const int v = dividend[i];
        quotient[i-d] = v;
        for (int j = 0; j <= d; ++j) dividend[i-d+j] = mod(dividend[i-d+j] - v*monic[j]);
    }
    return quotient;
}
Values evaluate(const Poly& p) {
    Values values{};
    const int d = degree(p);
    for (int t = 0; t < 7; ++t)
        for (int j = d; j >= 0; --j) values[t] = mod(values[t]*t + p[j]);
    return values;
}

// Every h = z mod f satisfies h^7 = n^2 h. Row-reduce the
// F_7-linear operator Frob - n^2 I on the power basis of F_7[t]/f.
std::vector<Poly> cubeRoots(const Poly& f, int n) {
    const int d = degree(f);
    int matrix[6][6]{};
    Poly t7{}, column{1};
    t7[7] = 1;
    divide(t7, f);
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) matrix[j][i] = column[j];
        matrix[i][i] = mod(matrix[i][i] - n*n);
        column = product(column, t7);
        divide(column, f);
    }
    std::vector<int> pivots, free;
    for (int col = 0; col < d; ++col) {
        const int row = int(pivots.size());
        int pivot = row;
        while (pivot < d && matrix[pivot][col] == 0) ++pivot;
        if (pivot == d) { free.push_back(col); continue; }
        std::swap(matrix[row], matrix[pivot]);
        int scale = inv(matrix[row][col]);
        for (int& x : matrix[row]) x = mod(x * scale);
        for (int j = 0; j < d; ++j) {
            if (j == row) continue;
            scale = matrix[j][col];
            for (int k = 0; k < d; ++k) matrix[j][k] = mod(matrix[j][k] - scale*matrix[row][k]);
        }
        pivots.push_back(col);
    }
    std::vector<Poly> roots;
    for (int index = 0; index < power7(int(free.size())); ++index) {
        int v = index;
        Poly h{};
        for (int i : free) { h[i] = v % 7; v /= 7; }
        for (size_t j = 0; j < pivots.size(); ++j) {
            int value = 0;
            for (int i : free) value -= matrix[j][i] * h[i];
            h[pivots[j]] = mod(value);
        }
        Poly residue = cube(h);
        divide(residue, f);
        if (residue == Poly{n}) roots.push_back(h);
    }
    return roots;
}

// Fix one sign for the leading coefficient. The higher A coefficients
// of g^2 determine every lower coefficient of g.
bool squareOfDegree(const Poly& square, int A, int leading) {
    Poly g{};
    g[A] = leading;
    const int scale = inv(2*leading);
    for (int j = A-1; j >= 0; --j) {
        int value = square[A+j];
        for (int i = j+1; i < A; ++i) value -= g[i]*g[A+j-i];
        g[j] = mod(scale*value);
    }
    return product(g, g) == square;
}

struct Quotient {
    Poly polynomial;
    Values at;
    int gLeading;
};
bool verify(int n, int A, int C) {
    const int B = (C + 2*A)/3;
    std::vector<Quotient> quotients;
    for (int top = 1; top < 7; ++top) {
        int leading = 1;
        while (leading < 7 && mod(3*leading*leading + 4*top*top*top) != 0) ++leading;
        if (leading == 7) continue;
        for (int i = 0; i < power7(B-C); ++i) {
            Poly q = digits(i, B-C);
            q[B-C] = top;
            quotients.push_back({q, evaluate(q), leading});
        }
    }
    int roots = 0, survivors = 0, hits = 0;
    for (int code = 0; code < power7(C-1); ++code) {
        Poly f = digits(code, C-1);
        f[C] = 1;
        const Values ff = evaluate(f);
        if (std::find(ff.begin(), ff.end(), 0) != ff.end()) continue;
        const Poly f3 = cube(f);
        for (const Poly& h : cubeRoots(f, n)) {
            ++roots;
            const Values hh = evaluate(h);
            for (const Quotient& q : quotients) {
                bool passes = true;
                for (int t = 0; t < 7 && passes; ++t) {
                    const int z = mod(hh[t] + ff[t]*q.at[t]);
                    const int g2 = mod((4*(n-z*z*z)*inv(ff[t]) - ff[t]*ff[t])*inv(3));
                    passes = g2 == 0 || g2 == 1 || g2 == 2 || g2 == 4;
                }
                if (!passes) continue;
                ++survivors;
                const Poly z = add(h, product(f, q.polynomial));
                Poly remainder = add(add(Poly{mod(4*n)}, cube(z), -4), f3, -1);
                const Poly threeSquare = divide(remainder, f);
                if (remainder != Poly{}) continue;
                if (squareOfDegree(add(Poly{}, threeSquare, inv(3)), A, q.gLeading)) ++hits;
            }
        }
    }
    std::printf("n=%d degrees=(%d,%d,%d) roots=%d candidates=%zu survivors=%d hits=%d\n",
                n, A, B, C, roots, roots*quotients.size(), survivors, hits);
    return hits == 0;
}
int main() {
    bool ok = true;
    for (int n : {2, 3, 4, 5}) {
        ok &= verify(n, 6, 3);
        ok &= verify(n, 9, 3);
        ok &= verify(n, 9, 6);
    }
    return ok ? 0 : 1;
}

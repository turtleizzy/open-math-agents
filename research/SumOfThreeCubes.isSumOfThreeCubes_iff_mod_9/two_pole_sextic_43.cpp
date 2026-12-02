// c++ -O2 -std=c++17 two_pole_sextic_43.cpp -o /tmp/two_pole_sextic_43
// Enumerate the nonsymmetric quadrics for t=10, n=28 over F_43.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>

constexpr int prime = 43;
constexpr int slope = 10;
constexpr int target = 28;
using Polynomial = std::vector<int>;  // ascending coefficients, no trailing zeros
using Samples = std::array<int, 13>;
std::array<int, prime> inverse{};
std::array<Samples, 13> interpolation{};

int mod(long long a) {
    int r = a % prime;
    return r < 0 ? r + prime : r;
}

void trim(Polynomial& f) {
    while (!f.empty() && !f.back()) f.pop_back();
}

Polynomial monic(Polynomial f) {
    assert(!f.empty());
    int factor = inverse[f.back()];
    for (int& a : f) a = mod(a * factor);
    return f;
}

Polynomial divide(Polynomial& f, const Polynomial& g) {
    assert(!g.empty());
    Polynomial q(f.size() < g.size() ? 0 : f.size() - g.size() + 1);
    while (f.size() >= g.size()) {
        int shift = f.size() - g.size();
        int c = mod(f.back() * inverse[g.back()]);
        q[shift] = c;
        for (size_t j = 0; j < g.size(); ++j)
            f[shift + j] = mod(f[shift + j] - c * g[j]);
        trim(f);
    }
    return q;
}

Polynomial quotient(Polynomial f, const Polynomial& g) {
    auto q = divide(f, g);
    assert(f.empty());
    return q;
}

Polynomial gcd(Polynomial f, Polynomial g) {
    while (!g.empty()) {
        divide(f, g);
        std::swap(f, g);
    }
    return monic(f);
}

void initialize() {
    for (int i = 1; i < prime; ++i)
        for (int j = 1; j < prime; ++j)
            if (mod(i*j) == 1) inverse[i] = j;
    int m[13][26]{};
    for (int i = 0; i < 13; ++i) {
        int power = 1;
        for (int j = 0; j < 13; ++j) {
            m[i][j] = power;
            power = mod(power*i);
        }
        m[i][i+13] = 1;
    }
    for (int j = 0; j < 13; ++j) {
        int pivot = j;
        while (pivot < 13 && !m[pivot][j]) ++pivot;
        assert(pivot < 13);
        std::swap(m[pivot], m[j]);
        int scale = inverse[m[j][j]];
        for (int& z : m[j]) z = mod(scale*z);
        for (int i = 0; i < 13; ++i) {
            if (i == j) continue;
            int factor = m[i][j];
            for (int k = 0; k < 26; ++k) m[i][k] = mod(m[i][k] - factor*m[j][k]);
        }
    }
    for (int i = 0; i < 13; ++i)
        for (int j = 0; j < 13; ++j) interpolation[i][j] = m[i][13+j];
}

Polynomial interpolate(const Samples& values) {
    Polynomial f(13);
    for (int i = 0; i < 13; ++i) {
        int sum = 0;
        for (int j = 0; j < 13; ++j) sum += interpolation[i][j] * values[j];
        f[i] = mod(sum);
    }
    trim(f);
    return f;
}

struct Quartic {
    long long A, B, C, L, M, f;
    // As a polynomial in S, coefficients are A, B, C, fL, f²M.
    Quartic(int h, int a, int b, int c, int d) {
        f = mod(h*h*h - target);
        int e = mod(b*h + d);
        A = mod(3*a*a + 1 + 4*slope*slope*slope);
        B = mod(6*a*e + 12*slope*slope*h);
        C = mod(3*e*e + 6*a*c*f + 12*slope*h*h);
        L = mod(6*c*e+4);
        M = mod(3*c*c);
    }
    int branch_value() const {
        // Ordinary quartic discriminant divided by f², also defined when f=0.
        int j4 = mod(256*A*A*A*M*M*M);
        int j3 = mod(-192*A*A*B*L*M*M);
        int j2 = mod(-128*A*A*C*C*M*M + 144*A*A*C*L*L*M - 27*A*A*L*L*L*L
                     + 144*A*B*B*C*M*M - 6*A*B*B*L*L*M - 27*B*B*B*B*M*M);
        int j1 = mod(-80*A*B*C*C*L*M + 18*A*B*C*L*L*L + 18*B*B*B*C*L*M - 4*B*B*B*L*L*L);
        int j0 = mod(16*A*C*C*C*C*M - 4*A*C*C*C*L*L - 4*B*B*C*C*C*M + B*B*C*C*L*L);
        return mod(mod(mod(mod(j4*f+j3)*f+j2)*f+j1)*f+j0);
    }
    int subresultant_value() const {
        // First principal subresultant with the S-derivative, omitting the nonzero -2A.
        long long D = mod(f*L), E = mod(f*f*M);
        return mod(16*A*A*C*E - 18*A*A*D*D - 6*A*B*B*E + 14*A*B*C*D
                   - 4*A*C*C*C - 3*B*B*B*D + B*B*C*C);
    }
};

int main() {
    initialize();
    int tested = 0, candidates = 0, excluded = 0;
    std::array<int,5> collision_counts{};
    const Polynomial fixed_fiber{mod(-target),0,0,1};
    for (int a=0; a<prime; ++a) for (int b=0; b<prime; ++b)
    for (int c=1; c<prime; ++c) for (int d=0; d<prime; ++d) {
        ++tested;
        Samples values;
        for (int i=0; i<13; ++i) values[i] = Quartic(i,a,b,c,d).branch_value();
        Polynomial branch = monic(interpolate(values));
        assert(branch.size() == 13);
        Polynomial derivative(12);
        for (int i=1; i<=12; ++i) derivative[i-1] = mod(i*branch[i]);
        Polynomial common = gcd(branch,derivative);
        if (common.size() < 5) continue;

        // Separate the roots of exact multiplicity i without factoring into irreducibles.
        Polynomial part = quotient(branch,common), double_roots{1};
        int odd_degree = 0;
        for (int i=1; part.size() > 1; ++i) {
            auto next = gcd(part,common);
            auto exact = quotient(part,next);
            if (i%2) odd_degree += static_cast<int>(exact.size())-1;
            if (i==2) double_roots = exact;
            common = quotient(common,next);
            part = next;
        }
        assert(common.size()==1);
        if (odd_degree > 4) continue;
        ++candidates;
        assert(odd_degree == 4);
        for (int i=0; i<13; ++i) values[i] = Quartic(i,a,b,c,d).subresultant_value();
        auto subresultant = interpolate(values);
        auto ordinary = quotient(double_roots,gcd(double_roots,fixed_fiber));
        int collisions = static_cast<int>(gcd(ordinary,subresultant).size())-1;
        assert(collisions >= 0 && collisions <= 4);
        ++collision_counts[collisions];
        if (collisions > 0) ++excluded;
    }
    assert(tested == 43*43*42*43 && candidates == 78 && excluded == 78);
    std::printf("Tested %d quartics. All %d candidates have extra ramification.\n",tested,candidates);
    for (int j=1; j<=4; ++j)
        std::printf("  %d such branch values: %d candidates\n",j,collision_counts[j]);
}

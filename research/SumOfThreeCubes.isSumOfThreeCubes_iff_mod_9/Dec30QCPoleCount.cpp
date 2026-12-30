// Exact differences #C(F_q) - #E(F_q) for the three cyclic covers in Dec30QCPole.md.
// Compile with g++ -O2 -std=c++17. Assertions are part of the checks.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

template<int p, int k, int t>
void check(std::array<int,4> expected) {
    // Base-p digits encode powers of X modulo X^k + X + t, constant term first.
    constexpr int q = k == 2 ? p*p : p*p*p*p;
    std::vector<int> log(q, -1), power(q-1);
    auto mod = [](int a) { return (a%p+p)%p; };
    auto step = [&](int x) {
        int lead = x/(q/p), shift = (x%(q/p))*p;
        return shift - shift%(p*p) + p*mod(shift/p-lead) + mod(-lead*t);
    };
    int v=1;
    for (int i=0; i<q-1; i++,v=step(v)) {
        assert(v && log[v] == -1);
        log[v]=i;
        power[i]=v;
    }
    assert(v==1); // Every nonzero element is a power of X.
    auto add = [](int x, int y) {
        int out=0;
        for (int i=0,w=1; i<k; i++,x/=p,y/=p,w*=p) out+=w*((x%p+y%p)%p);
        return out;
    };
    auto mul = [&](int x, int y) {
        return !x || !y ? 0 : power[(log[x]+log[y])%(q-1)];
    };
    auto div = [&](int x, int y) {
        assert(y);
        return !x ? 0 : power[(log[x]+q-1-log[y])%(q-1)];
    };
    auto weight = [](int exponent) { return exponent%3 == 0 ? 2 : -1; };
    int count=0, cM=0, cL=0, cLM=0;
    auto finite = [&](int l, int m) {
        count++;
        if (!m) {
            assert(l==1);
            m=1; // M/(L-1)^3 is 1/27 here, a nonzero cube.
        }
        cM+=weight(log[m]);
        if (!l) return; // L and LM ramify here.
        cL+=weight(log[l]);
        cLM+=weight(log[l]+log[m]);
    };
    for (int l=0; l<q; l++) {
        // A M^2 - B M + C = 0.
        int A=add(mul(4,l),mod(5));
        int B=add(mul(add(mul(4,l),mod(10)),l),mod(13));
        int u=add(l,p-1), C=mul(mul(u,u),u);
        if (!A) {
            finite(l,div(C,B));
            count++; // The other point has a simple pole of M.
            cL+=weight(log[l]);
            continue;
        }
        int delta=add(mul(B,B),mul(mul(p-4,A),C));
        if (!delta) {
            finite(l,div(B,mul(2,A)));
        } else if (!(log[delta]&1)) {
            int root=power[log[delta]/2];
            finite(l,div(add(B,root),mul(2,A)));
            finite(l,div(add(B,mul(p-1,root)),mul(2,A)));
        }
    }
    count++; // Unique point over L infinity. All three covers ramify.
    std::array<int,4> got{count,cM,cL,cLM};
    assert(got==expected);
    std::cout<<p<<" "<<k;
    for (int a:got) std::cout<<" "<<a;
    std::cout<<"\n";
}

int main() {
    check<11,2,7>({135,-28,12,-8});
    check<11,4,2>({14715,92,192,376});
    check<23,2,7>({495,74,96,64});
    check<23,4,11>({279675,-622,-192,580});
    check<41,2,12>({1755,2,84,130});
}

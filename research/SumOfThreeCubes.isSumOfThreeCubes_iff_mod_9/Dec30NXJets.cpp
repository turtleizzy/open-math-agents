// Reproduce the reduction at n = 1 and the rank used in Dec30NXJets.md.
// All arithmetic in elimination is modulo a prime.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr int prime = 65521;
constexpr int order = 87;
constexpr int degree = 57;
constexpr int weight = 2;
constexpr int top = 3*degree;
constexpr int rows = 1305;
using Vec = std::array<int,3*rows>;
using Column = std::array<int,rows>;

constexpr int residue(std::int64_t n) {
    return (n%prime+prime)%prime;
}

int inverse(int x) {
    int y=1;
    for (int d=prime-2; d>0; d/=2) {
        if (d%2) y=residue(std::int64_t(y)*x);
        x=residue(std::int64_t(x)*x);
    }
    return y;
}

// Monomials c^h v^a D^b, in ascending order of b, then a, then h.
// D = 4 + c v^2 - c^3. Terms with a+3b at least order are discarded.
constexpr int slot(int h,int a,int b) {
    return 3*(b*order-3*b*(b-1)/2+a)+h;
}

Vec times_c(const Vec& f) {
    Vec g{};
    auto add=[&](int h,int a,int b,int x) {
        if(a+3*b<order) {
            auto& y=g[slot(h,a,b)];
            y=residue(y+x);
        }
    };
    for (int b=0;3*b<order;++b)
        for (int a=0;a+3*b<order;++a) {
            int i=slot(0,a,b);
            add(1,a,b,f[i]);
            add(2,a,b,f[i+1]);
            add(0,a,b,4*f[i+2]);
            add(1,a+2,b,f[i+2]);
            add(0,a,b+1,-f[i+2]);
        }
    return g;
}

Vec times_c_minus_v(const Vec& f) {
    auto g=times_c(f);
    for (int b=0;3*b<order;++b)
        for (int a=1;a+3*b<order;++a)
            for (int h=0;h<3;++h) {
                int i=slot(h,a,b);
                g[i]=residue(g[i]-f[i-3]);
            }
    return g;
}

// Ordinary powers c^i (c-v)^j and Pascal coefficients.
Vec powers[degree+1][top+1];
int binom[degree+1][degree+1];

void prepare() {
    powers[0][0][0]=1;
    for (int i=0;i<=degree;++i) {
        binom[i][0]=1;
        for (int j=1;j<=i;++j)
            binom[i][j]=residue(binom[i-1][j-1]+binom[i-1][j]);
        if (i) powers[i][0]=times_c(powers[i-1][0]);
        for (int j=1;j<=top;++j) powers[i][j]=times_c_minus_v(powers[i][j-1]);
    }
}

Column column(int i,int j) {
    Vec v{};
    int l=std::max(0,j-2*i);
    int factor=1;
    for (int s=0;s<=l;++s) {
        std::int64_t f=residue(std::int64_t(binom[l][s])*factor);
        for (int k=0;k<3*rows;++k)
            v[k]=residue(v[k]+f*powers[i-s][j-2*s][k]);
        factor=residue(36*factor);
    }
    Column result{};
    for (int b=0;3*b<order;++b)
        for (int a=0;a+3*b<order;++a)
            for (int h=0;h<3;++h) {
                int k=slot(h,a,b);
                if ((a+h)%3==weight) result[k/3]=v[k];
                else assert(v[k]==0);
            }
    return result;
}

Column echelon[rows];

int main() {
    for(int p=2;p*p<=prime;++p) assert(prime%p!=0);
    prepare();
    int cols=0,rank=0;
    for (int i=0;i<=degree;++i)
        for (int j=0;j<=3*i;++j) {
            if ((i+j)%3!=weight || 6*i+j>377 || (i==57 && j==35)) continue;
            auto v=column(i,j);
            ++cols;
            for (int a=0;a<rows;++a) {
                if (!v[a]) continue;
                auto& u=echelon[a];
                std::int64_t f=v[a];
                if (!u[a]) {
                    f=inverse(v[a]);
                    for (int b=a;b<rows;++b) u[b]=residue(f*v[b]);
                    assert(u[a]==1);
                    ++rank;
                    break;
                }
                for (int b=a;b<rows;++b) v[b]=residue(v[b]-f*u[b]);
            }
        }
    std::cout<<"rows "<<rows<<", columns "<<cols<<", rank "<<rank<<"\n";
    return rank==rows?0:1;
}

// Enumerate cyclic Fermat plane normals with the necessary parity and norm conditions.
// Compile with c++ -std=c++17 -O3 search.cpp -o /tmp/cyclic-radial-search.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>

using Wide = __int128;
using Integer = long long;
using Word = std::uint64_t;
using Triple = std::array<int, 3>;

Integer cube(int x) { return Integer(x)*x*x; }

std::vector<int> odd_norms(int bound, bool integral_mode) {
    std::vector<int> factor(bound+1);
    for (int p=2; p<=bound; ++p) {
        if (factor[p]) continue;
        for (int z=p; z<=bound; z+=p) if (!factor[z]) factor[z]=p;
    }
    std::vector<int> norms;
    for (int a=1; a<=bound; a+=2) {
        if (integral_mode && a%3!=1) continue;
        bool allowed=true;
        for (int x=a; x>1;) {
            const int p=factor[x];
            int e=0;
            do { x/=p; ++e; } while (x%p==0);
            if (p%3==2 && e%2) { allowed=false; break; }
        }
        if (allowed) norms.push_back(a);
    }
    return norms;
}

struct ResidueFilter {
    int modulus, blocks;
    std::vector<Word> masks;
    ResidueFilter(int m, int p, const std::vector<int>& norms, bool integral_mode)
        : modulus(m), blocks((norms.size()+63)/64), masks(m*m*blocks) {
        std::vector<int> cubes(m), squares(m), targets(m);
        for (int x=0; x<m; ++x) {
            cubes[x]=cube(x)%m;
            squares[x*x%m]=1;
            targets[114*cubes[x]%m]=1;
        }
        std::vector<Triple> directions;
        if (!integral_mode && (m==27 || m==7 || m==19)) {
            for (int x=0; x<m; ++x) for (int y=0; y<m; ++y) for (int z=0; z<m; ++z) {
                if (!targets[(cubes[x]+cubes[y]+cubes[z])%m]) continue;
                int first=x%p ? x : (y%p ? y : z);
                if (first==1) directions.push_back({x,y,z});
            }
        }
        std::vector<char> allowed(m);
        for (int a=0; a<m; ++a) for (int b=0; b<m; ++b) {
            for (int c=0; c<m; ++c) {
                int t=cubes[c]-cubes[a]-cubes[b];
                int s=3*(4*cubes[a]*cubes[b]-t*t)%m;
                if (s<0) s+=m;
                bool ok=squares[s] && (a%p || b%p || c%p);
                if (ok && !directions.empty()) {
                    ok=std::any_of(directions.begin(),directions.end(),[&](const Triple& v) {
                        return (a*v[0]+b*v[1]+c*v[2])%m==0;
                    });
                }
                allowed[c]=ok;
            }
            Word* words=&masks[(a*m+b)*blocks];
            for (std::size_t i=0; i<norms.size(); ++i) {
                if (allowed[norms[i]%m]) words[i/64] |= Word(1)<<(i%64);
            }
        }
    }
    const Word* row(int a,int b) const { return &masks[((a%modulus)*modulus+b%modulus)*blocks]; }
};

int main(int argc, char** argv) {
    if (argc<2 || argc>3) return 1;
    const int bound=std::atoi(argv[1]);
    if (bound<3 || bound>180000) return 1;
    const bool integral_mode=argc==3 && std::string(argv[2])=="integral";
    if (argc==3 && !integral_mode) return 1;
    const auto norms=odd_norms(bound,integral_mode);
    const std::array<int,12> mods={27,7,13,19,31,37,43,61,67,73,79,97};
    std::vector<ResidueFilter> filters;
    for (int m:mods) filters.emplace_back(m,m==27?3:m,norms,integral_mode);
    const int count=norms.size();
    for (int i=0; i<count; ++i) for (int j=i+1; j+1<count; ++j) {
        const int a=norms[i], b=norms[j];
        const Integer A=cube(a), B=cube(b);
        const Wide product=Wide(4)*A*B;
        const long double length=std::sqrt((long double)A)+std::sqrt((long double)B);
        int upper=std::min(bound, int(std::cbrt(length*length))+1);
        // Enlarge the floating estimate until it is an upper bound in exact integers.
        while (upper<bound) {
            const Integer t=cube(upper+1)-A-B;
            if (t>=0 && Wide(t)*t>=product) break;
            ++upper;
        }
        const int end=std::upper_bound(norms.begin(),norms.end(),upper)-norms.begin();
        if (end<=j+1) continue;
        std::array<const Word*,12> row;
        for (int k=0; k<12; ++k) row[k]=filters[k].row(a,b);
        for (int block=(j+1)/64; block<=(end-1)/64; ++block) {
            Word bits=row[0][block]&row[1][block]&row[2][block]&row[3][block];
            if (bits) bits &= row[4][block]&row[5][block]&row[6][block]&row[7][block];
            if (bits) bits &= row[8][block]&row[9][block]&row[10][block]&row[11][block];
            while (bits) {
                const int k=64*block+__builtin_ctzll(bits);
                bits &= bits-1;
                if (k<=j || k>=end) continue;
                const int c=norms[k];
                const Integer t=cube(c)-A-B;
                const Wide ds=3*(product-Wide(t)*t);
                if (ds<=0 || std::gcd(std::gcd(a,b),c)!=1) continue;
                Integer root=std::sqrt((long double)ds);
                while (Wide(root)*root>ds) --root;
                while (Wide(root+1)*(root+1)<=ds) ++root;
                if (Wide(root)*root!=ds) continue;
                if (integral_mode && (Wide(3)*a*b*c)%root) continue;
                std::printf("%d %d %d %lld\n",a,b,c,root);
            }
        }
    }
}

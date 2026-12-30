// Exact Riemann-Roch test at 11 for Dec30QCPole.md.
// Compile with g++ -O2 -std=c++17. Assertions are part of the checks.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

using std::array;
using std::vector;
using std::size_t;
using F = std::uint8_t;
using Vec = vector<F>;
using Matrix = vector<Vec>;

constexpr int p=11, q=p*p, exponent=162;
constexpr F omega=115;

// a + b*r, r^2=2 is encoded as a+11*b with 0 <= a,b < 11.
F sum[q][q], product[q][q], negative[q], inverse[q], conjugate[q];
int base(int a) { return (a%p+p)%p; }
void init() {
    for (int x=0; x<q; x++) for (int y=0; y<q; y++) {
        int a=x%p, b=x/p, c=y%p, d=y/p;
        sum[x][y]=base(a+c)+p*base(b+d);
        product[x][y]=base(a*c+2*b*d)+p*base(a*d+b*c);
        if (!sum[x][y]) negative[x]=y;
        if (product[x][y]==1) inverse[x]=y;
        conjugate[x]=a+p*base(-b);
    }
    for (int i=1; i<q; i++) assert(inverse[i]);
}
F mul(F x, F y) { return product[x][y]; }
template<class ...T> F mul(F x, F y, T... a) { return mul(product[x][y],a...); }
F add(F x, F y) { return sum[x][y]; }
template<class ...T> F add(F x, F y, T... a) { return add(sum[x][y],a...); }
F cube(F x) { return mul(x,x,x); }

void addmul(Vec& x, F a, const Vec& y, size_t start=0) {
    if (!a) return;
    assert(x.size()==y.size());
    auto row=product[a];
    for (size_t i=start; i<y.size(); i++) x[i]=sum[x[i]][row[y[i]]];
}
Vec lin(const Vec& x, const Matrix& m) {
    assert(x.size()==m.size());
    Vec out(m.at(0).size());
    for (size_t i=0; i<x.size(); i++) addmul(out,x[i],m[i]);
    return out;
}

// Leftmost possible pivot at every step. One kernel vector per free column,
// in increasing order, with free coordinates given by the standard basis.
int rowrank(Matrix& a, Matrix *ker=nullptr) {
    int h=a.size(), w=a.at(0).size(), j=0;
    vector<int> piv;
    for (int i=0; i<w; i++) {
        int k=j;
        while (k<h && !a[k][i]) k++;
        if (k==h) continue;
        std::swap(a[k],a[j]);
        F s=inverse[a[j][i]];
        for (int l=i; l<w; l++) a[j][l]=product[s][a[j][l]];
        for (int l=j+1; l<h; l++) addmul(a[l],negative[a[l][i]],a[j],i);
        piv.push_back(i);
        j++;
    }
    if (!ker) return j;
    for (int i=0; i<w; i++) if (!std::count(piv.begin(),piv.end(),i)) {
        Vec v(w);
        v[i]=1;
        for (int k=j-1; k>=0; k--) {
            int s=piv[k];
            F z=0;
            for (int l=s+1; l<w; l++) z=sum[z][product[a[k][l]][v[l]]];
            v[s]=negative[z];
        }
        ker->push_back(v);
    }
    return j;
}

// Truncated power series with coefficient zero first.
int len;
Vec constant(int a, int r=0) {
    Vec t(len);
    if (r<len) t[r]=base(a);
    return t;
}
Vec operator+(Vec a, const Vec& b) { addmul(a,1,b); return a; }
Vec operator-(Vec a, const Vec& b) { addmul(a,p-1,b); return a; }
Vec operator*(int x, Vec a) {
    F s=base(x);
    for (F& z:a) z=product[s][z];
    return a;
}
Vec operator*(const Vec& a, const Vec& b) {
    assert(int(a.size())==len && int(b.size())==len);
    Vec t(len);
    for (int i=0; i<len; i++) if (a[i]) {
        auto row=product[a[i]];
        for (int j=0; j<len-i; j++) t[i+j]=sum[t[i+j]][row[b[j]]];
    }
    return t;
}
Vec inv(const Vec& a) {
    Vec b(len);
    b[0]=inverse[a[0]];
    assert(b[0]);
    for (int i=1; i<len; i++) {
        F s=0;
        for (int j=1; j<=i; j++) s=sum[s][product[b[i-j]][a[j]]];
        b[i]=product[b[0]][negative[s]];
    }
    return b;
}
Vec shift(const Vec& a, int d) {
    assert(d>=0);
    Vec b(len);
    for (int i=d; i<len; i++) b[i]=a[i-d];
    return b;
}
template<class G, class H> Vec hensel(F x, int n, G f, H df) {
    Vec t={x};
    for (int j=1; j<n; j*=2) {
        len=std::min(n,j*2);
        t.resize(len);
        t=t-f(t)*inv(df(t));
    }
    len=n;
    assert(t.at(0)==x);
    for (F y:f(t)) assert(!y);
    return t;
}

// type 0 is affine (m,u,z). At O (type 1) z is the value of z.
// At P (type 2) z denotes the value of z/m.
struct Point {
    int type;
    F m,u,z;
    Point act(F w) const {
        if (type==2) return *this;
        return {type,mul(w,m),mul(w,w,u),mul(w,z)};
    }
    Point conj() const { return {type,conjugate[m],conjugate[u],conjugate[z]}; }
    bool operator==(const Point& a) const {
        return std::tie(type,m,u,z)==std::tie(a.type,a.m,a.u,a.z);
    }
};
vector<Point> points;

void initPoints() {
    for (int m=0; m<q; m++) for (int u=0; u<q; u++) {
        if (add(cube(u),mul(2,m,m,u,u),mul(base(-18),m,u),
                mul(base(-27),cube(m)),base(-27))) continue;
        for (int z=0; z<q; z++) if (cube(z)==add(1,mul(2,cube(m)),mul(m,u))) {
            assert(z); // No rational point of this field at a finite branch.
            points.push_back({0,F(m),F(u),F(z)});
        }
    }
    for (int z=0; z<q; z++) {
        if (cube(z)==mul(base(-5),inverse[4])) points.push_back({1,0,0,F(z)});
        if (cube(z)==2) points.push_back({2,0,0,F(z)});
    }
    assert(points.size()==123);
}
int indexOf(Point t) {
    auto it=std::find(points.begin(),points.end(),t);
    assert(it!=points.end());
    return it-points.begin();
}

using Exp=array<int,3>;
vector<Exp> basis(int k) {
    vector<Exp> t;
    for (int a=0; a<=k; a++) for (int b=0; b<=k; b++) for (int c=0; c<=2; c++)
        if (std::min(a,b)<=1 && a+2*b<=2*k && 2*a+b+2*c<=2*k)
            t.push_back({a,b,c});
    assert(int(t.size())==12*k-12);
    return t;
}

// Coefficients through order n-1 of the sections in L(kH).
// dm,du,dz record powers of the local parameter removed from poles.
// The quartic and both charts are in Dec30QCPoleModel.lean.
Matrix jets(Point t, int k, int n, const vector<Exp>& mon) {
    Vec m,u,z;
    len=n;
    int dm=0,du=0,dz=0;
    auto root=[&](Vec a) {
        return hensel(t.z,n,[&](Vec x) {
            auto y=a;
            y.resize(len);
            return x*x*x-y;
        },[](Vec x) { return 3*x*x; });
    };
    if (!t.type) {
        auto param=[](F x) {
            Vec v=constant(1,1);
            v[0]=x;
            return v;
        };
        auto quartic=[](Vec x, Vec y) {
            return y*y*y+2*x*x*y*y-18*x*y-27*x*x*x-constant(27);
        };
        if (add(mul(3,t.u,t.u),mul(4,t.m,t.m,t.u),mul(base(-18),t.m))) {
            m=param(t.m);
            u=hensel(t.u,n,
                [&](Vec y) { return quartic(param(t.m),y); },
                [&](Vec y) { Vec x=param(t.m); return 3*y*y+4*x*x*y-18*x; });
        } else {
            u=param(t.u);
            m=hensel(t.m,n,
                [&](Vec x) { return quartic(x,param(t.u)); },
                [&](Vec x) { Vec y=param(t.u); return 4*x*y*y-18*y-81*x*x; });
        }
        z=root(constant(1)+2*m*m*m+m*u);
    } else if (t.type==1) {
        dm=1;
        du=2;
        Vec h=hensel(base(-2),n,
            [](Vec y) { return y+constant(2)-shift(18*y*y+27*y,3)-shift(27*y*y*y*y,6); },
            [](Vec y) { return constant(1)-shift(36*y+constant(27),3)-shift(108*y*y*y,6); });
        u=m=inv(h);
        z=root(constant(1)+18*m+27*m*m+shift(27*h,3));
    } else {
        dm=dz=2;
        du=1;
        Vec h=hensel(mul(2,inverse[base(27)]),n,
            [](Vec y) { return constant(2)-27*y+shift(y-18*y*y,3)-shift(27*y*y*y*y,6); },
            [](Vec y) { return constant(-27)+shift(constant(1)-36*y,3)-shift(108*y*y*y,6); });
        m=u=inv(h);
        z=m*root(constant(2)+shift(h,3)+shift(h*h*h,6));
    }

    Matrix jet(n,Vec(mon.size()));
    std::map<Exp,Vec> raw;
    int j=0;
    for (auto [a,b,c]:mon) {
        Vec y;
        if (c) y=raw.at({a,b,c-1})*z;
        else if (b) y=raw.at({a,b-1,c})*u;
        else if (a) y=raw.at({a-1,b,c})*m;
        else y=constant(1);
        raw[{a,b,c}]=y;
        int off=(t.type ? 2*k : 0)-dm*a-du*b-dz*c;
        assert(off>=0);
        for (int i=off; i<n; i++) jet[i][j]=y[i-off];
        j++;
    }
    return jet;
}

int main() {
    init();
    initPoints();
    assert(cube(omega)==1 && omega!=1);

    // All F_11-rational effective divisors of degree 1 or 2.
    vector<int> rat;
    vector<vector<int>> list[3];
    for (int i=0; i<int(points.size()); i++) {
        int j=indexOf(points[i].conj());
        if (i==j) {
            rat.push_back(i);
            list[1].push_back({i});
        }
        if (j>i) list[2].push_back({i,j});
    }
    for (int i:rat) for (int j:rat) if (i<=j) list[2].push_back({i,j});
    assert(list[1].size()==9 && list[2].size()==102);

    for (int h:{1,2}) {
        int k=h==1 ? 16 : 30;
        auto mon=basis(k);
        int dim=mon.size(), r=dim-exponent*h;
        vector<Matrix> jetsAt;
        Matrix eval(dim);
        for (int i=0; i<int(points.size()); i++) {
            Point rev=points[i].act(mul(omega,omega));
            bool repeat=h==2 && rev==rev.conj();
            auto a=jets(points[i],k,repeat ? 2*exponent : exponent,mon);
            jetsAt.push_back(a);
            for (int j=0; j<dim; j++) eval[j].push_back(a[0][j]);
        }

        int fixed=0, ruledOut=0;
        for (const auto& D:list[h]) {
            vector<int> B, BC;
            for (int i:D) {
                Point t=points[i].act(omega);
                B.push_back(indexOf(t));
                BC.push_back(indexOf(t.conj()));
            }
            std::sort(B.begin(),B.end());
            std::sort(BC.begin(),BC.end());
            if (B==BC) {
                fixed++;
                continue;
            }

            // W is the kernel imposing vanishing to order 162 along B.
            Matrix a,W;
            for (int i=0; i<h; i++) {
                int j=B[i];
                size_t off=i && B[i-1]==j ? exponent : 0;
                assert(off+exponent<=jetsAt[j].size());
                auto start=jetsAt[j].begin()+off;
                a.insert(a.end(),start,start+exponent);
            }
            int z=rowrank(a,&W);
            assert(z==exponent*h && int(W.size())==r);
            Matrix EW,EV;
            for (Vec x:W) {
                EW.push_back(lin(x,eval));
                for (F& y:x) y=conjugate[y];
                EV.push_back(lin(x,eval));
            }

            // f and g have coefficient vectors (1,a,a^2,...) for a=2+r and 7.
            auto section=[&](F alpha) {
                Vec v(r);
                F w=1;
                for (F& x:v) {
                    x=w;
                    w=mul(w,alpha);
                }
                return lin(v,EW);
            };
            Matrix test;
            for (const Vec& f:{section(13),section(7)}) for (Vec x:EV) {
                for (size_t i=0; i<x.size(); i++) x[i]=product[f[i]][x[i]];
                test.push_back(x);
            }
            assert(rowrank(test)==2*r);
            ruledOut++;
        }
        std::cout<<"degree "<<h<<", fixed "<<fixed<<", ruled out "<<ruledOut
                 <<", product rank "<<2*r<<"\n";
        assert(fixed==h && ruledOut==int(list[h].size())-h);
    }
}

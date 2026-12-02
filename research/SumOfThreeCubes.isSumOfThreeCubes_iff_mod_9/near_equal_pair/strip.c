/* Modular filter for the two-dimensional continued-fraction strips. */
#include <stdint.h>
#include <stdlib.h>

#define P 65521
#define Q 65519
#define SCALE_BITS 40
#define SCALE ((int64_t)1 << SCALE_BITS)

struct filter {
    int prime;
    int cube[P];
    int inverse_three[P];
    unsigned char square[P];
};

static struct filter filters[2];
static int target;

static int residue(int64_t a, int p) {
    int r=(int)(a%p);
    return r<0?r+p:r;
}

void setup(int n, int bound) {
    target=n;
    for (int j=0;j<2;j++) {
        struct filter *f=&filters[j];
        int p=j?Q:P;
        f->prime=p;
        int *inv=calloc((size_t)p,sizeof(*inv));
        if (!inv) abort();
        inv[1]=1;
        for (int i=2;i<p;i++) inv[i]=p-(int)((int64_t)(p/i)*inv[p%i]%p);
        for (int i=0;i<p;i++) {
            f->cube[i]=(int)((int64_t)i*i%p*i%p);
            f->inverse_three[i]=inv[3*i%p];
            f->square[i]=0;
        }
        for (int t=0;t<=bound;t++) {
            if ((residue(n,9)==3 || residue(n,9)==6) && t%3!=0) continue;
            f->square[(int64_t)t*t%p]=1;
        }
        free(inv);
    }
}

static int possible(const struct filter *f, int s, int w, int sign) {
    int p=f->prime;
    int r=residue(4*(int64_t)f->cube[w]+4*(int64_t)sign*target-f->cube[s],p);
    if (!s) return !r;
    return f->square[(int64_t)r*f->inverse_three[s]%p];
}

/* row contains consecutive p_j,p_{j-1},q_j,q_{j-1} modulo each filter prime. */
typedef void (*emit_func)(int a,int b,int sign);
uint64_t interval(const int *row,int c,int k,int64_t ratio_scaled,emit_func emit) {
    uint64_t visits=0;
    for (int b=-k;b<=k;b++) {
        const int cap=abs(b)<2?c:(k/(abs(b)-1)<c?k/(abs(b)-1):c);
        const int offset=(int)((b*ratio_scaled)/SCALE);
        const int first=-2-offset;
        int sm[2],wm[2];
        for (int j=0;j<2;j++) {
            const int *r=row+4*j;
            sm[j]=residue((int64_t)first*r[0]+(int64_t)b*r[1],filters[j].prime);
            wm[j]=residue((int64_t)first*r[2]+(int64_t)b*r[3],filters[j].prime);
        }
        for (int a=first;a<=cap+3-offset;a++) {
            visits++;
            for (int sign=-1;sign<=1;sign+=2) {
                if (possible(filters,sm[0],wm[0],sign) && possible(filters+1,sm[1],wm[1],sign)) emit(a,b,sign);
            }
            for (int j=0;j<2;j++) {
                int p=filters[j].prime;
                sm[j]+=row[4*j]; if(sm[j]>=p) sm[j]-=p;
                wm[j]+=row[4*j+2]; if(wm[j]>=p) wm[j]-=p;
            }
        }
    }
    return visits;
}

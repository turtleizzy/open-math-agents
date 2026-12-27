# An integral plane cubic for each frame

For integers $n,k$ write
$$
 T(w,y)=w^3-(n+3k)y^3-3(n+2k)wy-(n^2+3nk+3k^2).
$$
The frame parameter of a triple is $k=-(x+y)(x^2-xz+z^2)$ as in the [matrix construction](Dec27MxApprox.md).

**Fixed frame.** For $k\ne0$ and any prescribed $y$, the level $x^3+y^3+z^3=n$ is attained in integers at this frame if and only if
$$
                T(w,y)=0,\qquad d=w+y^2\mid k
$$
for some integer $w$. On a point of the cubic with $d\ne0$, put $A=yd+k$ and $B=wy+n+k$. The inverse is
$$
                   x=-A/d,\qquad z=B/d .
$$
Even without imposing $d\mid k$, these coordinates give a rational triple of level $n$ and frame $k$. This follows from
$$
 T(w,y)=d^3-(A^2+AB+B^2),\qquad B-A=n-y^3.
$$
Indeed $x^2-xz+z^2=d$ and $x^3+z^3=(x+z)d$. If $d\mid k$ then $d\mid A$ and $d^3\mid B^3$ by the difference of cubes. Conversely take $w=x^2-xz+z^2-y^2$. [Integral equivalence in Lean](Dec27MxHesse.lean)

## Only the split primes need testing

Given an integral point with $d\ne0$, one has $d>0$. Its exact common denominator is
$$
           e=\frac{d}{\gcd(d,k)}=\frac{d}{\gcd(d,n-y^3)} .
$$
Every prime dividing $e$ is $1\bmod3$. Consequently the following is equivalent to the original conjecture.

> For every admissible signed $n$, find integers $k,w,y$ with $T(w,y)=0$, $d\ne0$ and
> $$
>      \text{for all primes }p\equiv1\bmod3,\qquad
>      p^i\mid d\ \Longrightarrow\ p^i\mid k\quad(i\ge0).
> $$

Here $k=0$ is permitted. The axis case $x=z=0$ can be replaced by $(1,y,-1)$ to ensure $d>0$.
[Original Lean predicate and equivalence](Dec27MxExact.lean)

To prove the assertions, put $g=\gcd(d,k)$, $d=ge$, $A=gu$. Then $g\mid B$ by $A^3-B^3=(A-B)d^3$. Write $B=gv$. We have
$$
 (e,u)=1,\qquad u^2+uv+v^2=g e^3,\qquad k=g(u-ey),\qquad n-y^3=g(v-u).
$$
Any common prime of $e,v$ would divide $u$. If $3\mid e$, the quadratic form is divisible by nine and forces $3\mid u,v$. Therefore $e$ is prime to three and to $v-u$, the latter by reduction of the quadratic form at any common prime. This proves the denominator formulas with $x=-u/e,\ z=v/e$. If $p\equiv2\bmod3$ divides $e$ then $u^3\equiv v^3\bmod p$, hence $u\equiv v\bmod p$, a contradiction.
[Normalization](Dec27MxDenom.lean) · [Split prime criterion](Dec27MxSplit.lean)

## A complete product description

Let $E=\mathbb Z[\omega]$ with $\omega^2+\omega+1=0$. Use $N(i+j\omega)=i^2-ij+j^2$ and $\ell(i+j\omega)=i+j$.

Every integral point above with $d>0$ gives nonzero $L,C\in E$ with
$$
 n=y^3+N(L)\ell(LC^3),\qquad N(C)=e,\quad N(L)=g,
 \qquad LC^3=-u+v\omega.
$$
In particular $(C,\bar C)=1$ and $(N(C),\ell(LC^3))=1$ are possible simultaneously.

For the proof put $\alpha=-u+v\omega$ and choose $C=\gcd_E(e,\alpha)$. The [Euclidean algorithm](EisensteinResidual.lean) works in $E$. Now $N(\alpha)=g e^3$ and $(\alpha-\bar\alpha)^2=-3v^2$ is coprime to $e$. Hence $C$ is coprime to $\bar\alpha$, so $C^3\mid\alpha$ since $C^3\mid N(\alpha)$. Moreover $C,\bar C$ are coprime divisors of $e$, so $N(C)\mid e$. In the other direction expand the norm of a Bézout expression $C=ae+b\alpha$ to get $e\mid N(C)$. This fixes the norm and gives $L=\alpha/C^3$. [Extraction in Lean](Dec27MxEis.lean)

Conversely, any nonzero $L,C$ satisfying this level equation give a point, even without coprimality. For $LC^3=p+q\omega$, $h=N(L),\ f=N(C)$, take
$$
       d=hf,\qquad w=d-y^2,\qquad k=h(-p-yf).
$$
Indeed $A=-hp,\ B=hq$. The output is $(p/f,y,q/f)$. **The single test $f\mid p+q$ suffices for integrality**, by the second denominator formula. Without coprimality the reduced denominator is $f/\gcd(f,p+q)$. [Both directions and sufficient test](Dec27MxProduct.lean)

This description turns the search for a point on the intermediate cubic into the search for a product of two Eisenstein integers and an ordinary integer $y$. The existence of a product passing the final divisibility test at every admissible level is open here.

## Checks and sample

At level three the point $(k,w,y)=(-2567,657,-20)$ leaves denominator seven. The point $(-2,0,1)$ has denominator one. At level 114 there is a point
$$
 (k,w,y)=(-2648838454,-3288738,2993),\quad d=5669311,\quad g=199 .
$$
It has $e=28489=31\cdot919$, with neither prime dividing $k$. Explicitly
$$
    (-71956831)^3+(28489\cdot2993)^3+(-62774026)^3=114\cdot28489^3 .
$$
This is a rational representation only. [Kernel checks](Dec27MxExamples.lean)

The [sample search](Dec27MxSurvey.cpp) uses $C=a+b\omega$, $1\le 2b\le a$, $(a,b)=1$, $3\nmid N(C)$ and $L=i+j\omega$ with $0<N(C)N(L)\le13000^2$. It retains only products with $f>1$ and $(f,p+q)=1$. For $1\le n\le20000$, it found such points at 15,528 of the 15,556 admissible levels. All 28 unfilled levels are $3$ or $6$ modulo nine. These counts refer to the sample. No inference of impossibility at an unfilled level is intended.

Run the following in the research directory. The [independent Python check](Dec27MxVerify.py) uses arbitrary precision integers to verify every recorded witness against the original cubic, the plane equation, and the denominator test. The full sample is a computation outside Lean.

~~~sh
g++ -O3 -std=c++20 Dec27MxSurvey.cpp -o /tmp/mxsurvey
/tmp/mxsurvey | python3 Dec27MxVerify.py
~~~

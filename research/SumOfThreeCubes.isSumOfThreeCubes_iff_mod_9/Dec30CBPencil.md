# A quadratic pencil on the toric surface

Write a [toric row](Dec30NXToric.md) at level \(n\) as
\[
                 a+b+c=n,\qquad abc=d^3,\qquad d\ne0 .
\]
If the row is primitive, a rational cube ratio \(a/c\) suffices
to recover a sum of three integer cubes. Here is a transfer that
can also succeed when \(a/c\) is **not** a rational cube.

* A given row with \(a\ne b\) admits a finite test at each noncube level.
  The only trial parameters needed are two signed divisors.
* There are arbitrarily large noncube levels where this transfer
  succeeds from a primitive row even after imposing local cubes at all
  powers of \(3n\) and any additional fixed modulus, and excluding
  any finite list of global cube classes including the trivial one.
* For each fixed \(n\ne0\) and \(s\in\mathbb Q^\times\), only finitely
  many rows with \(d/c=s\) can succeed. This applies to the whole
  conic, including all of its Pell orbits. The threshold is ineffective.

The first two results and the algebraic parts of the third have Lean
4.33.1 proofs in namespace ThreeCubesResearch.Bridge. The dependency
reports for the cited results list only propext, Classical.choice and
Quot.sound or subsets of them. The [fixed-conic argument](Dec30CBFixed.md)
uses the Subspace Theorem on paper. Existence of a passing row for
every required noncube level remains open.

## From a tangent and a secant

For coprime integers \(u,v\), write \(w=-u-v\) and
\[
\begin{aligned}
 H&=u^2+uv+v^2,\\
 X&=aH-(a-b)v^2,& Y&=bH+(a-b)u^2,& Z&=dH,\\
 J&=au^3-bv^3,& L&=(2a+b)u+(a+2b)v .
\end{aligned}
\]
The [factored identity](Dec30CBForm.lean) is
\[
                  X^3+Y^3+Z^3=H\big(nabH^2+(a-b)JL\big).       \tag{1}
\]
A hit requires \(X=gx,\ Y=gy,\ Z=gz\) for some nonzero integer
\(g\), and the right side of (1) equal to \(ng^3\).
The output then satisfies \(x^3+y^3+z^3=n\).

One geometric derivation works over the rationals. Suppose \(n\ne0\),
put \(\ell=(au+bv+cw)/n,\ F=\ell H+uvw\), and move from
\((a,b,c,d)\) along the direction
\[
       (a(u-\ell),b(v-\ell),c(w-\ell),-d\ell).
\]
The cubic equation on this line is \(d^3t^2(-H+tF)=0\).
When \(F\ne0\), the third point is
\((au^3,bv^3,cw^3,duvw)/F\).
Swap its first two entries and take the secant with the original row.
The [three secant identities](Dec30NXTorLine.lean) show that its
unnormalized output has first three entries
\(c(X^3,Y^3,Z^3)/F^2\) in the nondegenerate case.
The direct identity (1) needs none of the divisions of this derivation.

## The scale and the rank condition

For every integer \(g\), the [content calculation](Dec30CBContent.lean)
gives the exact test
\[
   g\mid X,Y,Z\quad\Longleftrightarrow\quad
   g\mid(a-b)uv,\qquad g\mid H\gcd(au,bv,d).
\]
In a hit there is a [stronger restriction](Dec30CBSharp.lean)
\[
                     H\mid ng,\qquad H\mid n(a-b),\qquad z\mid nd.       \tag{2}
\]
Indeed \(H\mid gz\) and \(H\mid g((u+v)x-vy)\). Therefore
\(H\mid g v^3 n\), as \(v^3+(u+v)^3=H(u+2v)\).
Use \((H,uv)=1\), the content calculation and \(gz=dH\).
In particular \(3\max(u^2,v^2)\le4|n(a-b)|\) when \(n(a-b)\ne0\).

Set
\[
 A=na,\quad B=nb,\quad C=nc,\quad R=nd,\qquad
 S=ng/H,\quad K=n(a-b)/H,\quad P=Sx,\quad Q=Sy .
\]
For \(n\ne0\) these are integers and \(S\ne0\).
The [scaled equations](Dec30CBScale.lean) give
\[
      A-P=Kv^2,\qquad Q-B=Ku^2,\qquad P-Q=Kuv,\qquad Sz=R .
\]
In particular
\[
                         (A-P)(Q-B)=(P-Q)^2 .                     \tag{3}
\]
Conversely, [rank one](Dec30CBRank.lean) gives a primitive direction
and an integer \(K\) from (3). When the output is primitive,
\(g=SH/n\) is automatically integral because \(gx,gy,gz\) are.
The [equivalence](Dec30CBRecover.lean) uses primitivity only here.
The following test uses (3) itself, allowing any integral output.

## Two divisor choices

Fix a noncube \(n\) and a row with \(a\ne b\).
Try each signed divisor \(S\) of \(nd\) and put \(z=nd/S\).
Next try each signed divisor \(i\) of \(n-z^3\).
Set
\[
 T=A+B,\quad D=A-B,\quad m=nS^3-R^3,\quad h=Si,\qquad
 I=2Th^2+(D^2-T^2)h-4m .
\]
Require the [quartic](Dec30CBQuartic.lean) and one integer \(j\)
of the same parity as \(i\) satisfying
\[
             3I^2-4D^2h(4m-h^3)=0,\qquad 2DhSj=I .             \tag{4}
\]
Here \(DhS\ne0\), so \(j\) is uniquely determined.
The output has \(x=(i+j)/2,\ y=(i-j)/2\).
In fact with \(W=Sj\), the cubic and (3) say
\[
 h^3+3hW^2=4m,\qquad (h-T)^2+3W^2+2DW=D^2 .
\]
Subtract \(h\) times the second residual from the first.
This gives the linear equation of (4), and then substitution gives
the quartic. The [integer equivalence](Dec30CBTest.lean) includes
both directions.

For a noncube \(n\), an integral three-cube representation exists
if and only if \(n\) is already a sum of two cubes, \(n=3x^3\),
or some row with \(a\ne b,\ d\ne0\) passes (4).
Indeed, from a remaining representation order the output with
\(x\ne y\) and take \((a,b,c,d)=(x^3,y^3,z^3,xyz)\) and
\(S=nxy\). This [pointwise equivalence](Dec30CBEquiv.lean)
allows the row to vary and gives no uniform finite search for it.

## A positive family beyond the trivial class

Let \(M>0\), prescribe a finite set of classes in
\(\mathbb Q^\times/\mathbb Q^{\times3}\), and include the trivial class.
There are arbitrarily large positive noncubes \(n\equiv-1\bmod 18M\)
where a primitive row with \(cd<0\) passes (1) and satisfies
\[
 a,b,c\text{ each cubes modulo }(3Mn)^j\quad(j\ge1),\qquad
 [a/c]\text{ outside the prescribed set}.
\]
The transfer gives a signed representation different even up to
permutation from a second representation with all entries positive.
See [Family.success](Dec30CBSuccess.lean).

Choose a large positive multiple \(t\) of \(18M\) and write
\[
 b_0=-t^3-1,\quad r=3(1+b_0+b_0^2),\quad z=t-1,\quad
 n=(t^2r)^3+(tr)^3+z^3 .
\]
Take
\[
          (a,b,c,d)=(b_0r^3,b_0^2r^3,z^3,b_0r^2z).
\]
With \(u=1+2b_0,\ v=-2-b_0\) we have \(H=r,\ L=0\).
These parameters are coprime since \(u+2v=-3\) and \(3\nmid u\).
At scale \(g=b_0r^3\) the [explicit output](Dec30CBFamily.lean) is
\[
       x=-1+3b_0+6b_0^2+b_0^3,\qquad
       y=1+6b_0+3b_0^2-b_0^3,\qquad z=t-1.
\]
For \(t\ge2\) one has \(x<0<y\) and
\[
  L_0^3<n<(L_0+1)^3,\qquad L_0=3t^8+4t^5+11t^2/3\in\mathbb Z.
\]
Expand both gaps in \(t-1\) to get polynomials with positive
coefficients. [Signs and noncube property](Dec30CBInterval.lean).

Modulo \(z\), \(b_0\equiv-2,\ r\equiv9\), and \((z,6)=1\).
Thus \(z\) is prime to \(t b_0 r\), which gives primitivity.
For the [local cubes](Dec30CBAt.lean), \(b_0\equiv-1\bmod 9M\).
Also \(b_0(-tr)^3=n-z^3\), where \(3trz\) is prime to \(n\).
Lift at \(9M\) and \(n\), combine by CRT and form the three products.

Finally choose a prime \(p>18M\) avoiding all numerators and
denominators of the prescribed nonzero rationals, and impose
\(-t\equiv1+p\bmod p^2\). Then \(v_p(b_0)=1\) since
\(b_0\equiv3p\bmod p^2\). As \(a/c=b_0(r/z)^3\), this excludes
all the listed classes. See the [valuation](Dec30CBPrivate.lean)
and [choice of the parameter](Dec30CBChoice.lean).

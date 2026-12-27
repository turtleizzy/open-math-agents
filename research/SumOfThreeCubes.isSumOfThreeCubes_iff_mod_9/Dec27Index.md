# A degree restriction on square factors and a sharp cubic example

Call a level \(n\in\mathbb Q\) repeated when \(2a^3+b^3=n\) for some rational \(a,b\). This is a restriction on the level, independent of which integral representation one might try to find.

**Theorem.** Suppose \(n\) is not repeated. For all \(U,Z\in\mathbb Q[T]\) every divisor of
\[
                        4(n-Z^3)-U^3
\]
has degree divisible by three. In particular, in a polynomial identity
\[
             4(n-Z^3)-U^3 = 3U R^2 P                                   \tag{1}
\]
all of \(U,R,P\) have degrees divisible by three. Hence a linear or quadratic remainder \(P\) is impossible, including the case where \(P\) was intended to give a Pell equation. A nonconstant \(U\), nonconstant \(R\) and nonconstant \(P\) of degree three each are possible, even with an integral specialization. The example below has the smallest possible maximum of the degrees of \(U,Z\) under those three nonconstancy conditions. Indeed the right side of (1) must have degree at least twelve. See the [degree bound](Dec27IndexOptimal.lean).

[Divisor theorem](Dec27IndexRepeated.lean) · [Three degrees, local obstruction and example](Dec27IndexSharp.lean)

## The general descent behind the theorem

Let \(K\) be any field and
\[
             F(X)=\sum_{i\in I} w_i\ell_i(X)^3
\]
a finite sum of cubes of linear forms in three variables with weights in \(K\).
Suppose the only zero of \(F\) over \(K\) is the zero vector. If an irreducible \(p\in K[T]\) divides \(F(a)\) for a polynomial triple \(a\) nonzero modulo \(p\), then \(3\mid\deg p\). This is the statement [three_dvd](Dec27IndexDescent.lean). No smoothness or separability assumption is needed.

Suppose instead that \(d=\deg p\) is prime to three. Set \(m=\lfloor 2d/3\rfloor\) and \(E=K[T]/(p)\). Seek three polynomials \(b_j\) of degrees at most \(m\) and \(u\in E\) with \(b_j\equiv u a_j\bmod p\). This is a homogeneous linear system with \(3(m+1)+d>3d\) unknowns and \(3d\) equations over \(K\). Its nonzero solutions have \(u\ne0\) since \(m<d\). Therefore \(b\) gives another nontrivial zero modulo \(p\). See the [linear argument](Dec27IndexLinear.lean).

For any nonzero polynomial triple \(v\) the leading coefficients in the maximal degree cannot annihilate \(F\). Consequently
\[
             \deg F(v)=3\max_j \deg v_j,\qquad F(v)\ne0.
\]
The [coefficient calculation](Dec27IndexDegree.lean) and [shortening step](Dec27IndexFactor.lean) give \(0\ne F(b)\) with \(\deg F(b)<2d\).

Minimize \(\deg F(b)\) among all nontrivial zeros modulo \(p\). Write \(F(b)=pq\). Then \(\deg q<d\) and \(3\nmid\deg q\), so \(q\) has an irreducible factor \(r\) of degree prime to three. If \(r\) divides all three entries of \(b\), cancel it, preserving a nontrivial zero modulo \(p\) and lowering the degree by \(3\deg r\). Otherwise \(r\) itself admits a nontrivial zero and we descend in the degree of the prime. This proves the general assertion.

Take \(F=2A^3+B^3-nD^3\). A nontrivial rational zero would have \(D\ne0\) by Fermat's theorem for exponent three, hence would make \(n\) repeated. Applied to \((A,B,D)=(U,2Z,2)\), the descent shows that every irreducible factor has degree divisible by three. The stronger [degree_closed](Dec27IndexRepeated.lean) permits arbitrary polynomial \(D\) coprime to the tested divisor. For example, every level \(21(1+21k)\), \(k\in\mathbb Z\), is admissible and not repeated. Seven divides it exactly once, and \(2x^3+y^3\) has no nontrivial zero modulo seven.

## Producing the cubic

Choose rational \(t\notin\{0,1,2\}\), and write
\[
 \begin{aligned}
   Q&=t^2-4t+6,\qquad L=\frac{3t(t-2)}{4(t-1)^2 Q},\\
   J&=\frac{(t-1)^2(t+2)}{3(t-2)},\qquad C=\frac{t^2-2}{t(t-2)} .
 \end{aligned}
\]
Then \(LJ=t(t+2)/(4Q)\) and
\[
       L(V-1)^3(V-J)+V^3/4-LJ=LV(V-t)^2(V-C).
\]
This identity results from imposing a double root at \(V=t\) after removing the factor \(V\). In particular \(V=J+r^3/L\) gives the cubic test
\[
            3v^2=4L(C-J)-4r^3 .
\]
For any rational \(h\), set \(n=h^3LJ\). A rational point \(r,v\) gives the rational triple
\[
  \left(\frac h2(V+v(V-t)),\ \frac h2(V-v(V-t)),\ hr(V-1)\right)
\]
at level \(n\). Its integrality requires an additional check. The parameter constraint on \(n\) is substantive. It implies
\[
       ((4n-h^3)t-8n-h^3)^2=h^6+40nh^3-32n^2 .
\]
[Parameter identities, transfer and sextic constraint](Dec27IndexVertical.lean)

For \(t=3/2,\ h=12\), the level is \(1008\). Substitute \(r=3T-1\). Now (1) holds with
\[
 U=-7-12r^3,\quad Z=r(U-12),\quad R=U-18,\quad
 P=1-12T+36T^2-36T^3 .
\]
At \(T=0\), these specialize to \(5,7,-13,1\), and the triple is \((-4,9,7)\). The prime seven proves that this level is not repeated. The [Lean example](Dec27IndexSharp.lean) verifies the obstruction, identity, degrees and integral specialization. Existence at each admissible integer remains open.

## A specialization with exactly one factor of three

With \(t=13/7,\ h=42014340676\) we obtain
\[
  L=-637/4752,\qquad J=-324/49,\qquad C=-71/13 .
\]
The elliptic equation for \(r,v\) has the point
\[
           r=-5564/363,\qquad v=553363/7986 .
\]
One way to find this point is to put \(X=-12r,\ Y=36v\), yielding \(Y^2=X^3+1728L(C-J)\). A search with PARI/GP on its minimal model \(Y_0^2=X_0^3-472201532\) returned \((22256,3320178)\). Here \(X=X_0/11^2,\ Y=Y_0/11^3\).

The [Lean certificate](Dec27IndexSample.lean) uses the rational point directly and checks the recovered integral identity
\[
 \begin{aligned}
 &39656390406300611^3-38527974670954195^3-17295513453652720^3\\
 &\qquad=65736198957770903083037646386256.
 \end{aligned}
\]
Exactly one factor of \(13\) obstructs any rational representation with two equal coordinates. This exhibits a second level with a genuine integral specialization. The rank search is unnecessary to verify either conclusion.

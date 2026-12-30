# Bounded unitary similitudes and an exact test on six integers

Let \(E=\mathbb Z[\omega]\), where \(\omega^2+\omega+1=0\). Write
\(Qb=b\bar b\), \({\rm Tr}\,b=b+\bar b\), \(F(y+z\omega)=y+z\).
Fix a signed noncube integer \(n\). In \(R=E[\theta]\) with \(\theta^3=n\),
let the bar fix \(\theta\), let \(\sigma\theta=\omega\theta\) with
\(\sigma|_E=1\), and set \(a^\#=(\sigma a)(\sigma^2 a)\), \(Na=a a^\#\).
Use the matrices from [the integral unitary orbit](Dec29FXUnitary.md),
\[
 J=\begin{pmatrix}1&0&0\\0&0&1\\0&1&0\end{pmatrix},\qquad
 X=\begin{pmatrix}0&0&1\\1&0&0\\0&n&0\end{pmatrix},\qquad
 M=\begin{pmatrix}x&0&\bar b\\ b&\omega x&0\\0&e&\bar\omega x\end{pmatrix},
 \qquad b=y+\omega z,\quad e=F(b).
\]

## Every ordered triple lifts

For \(x,y,z\in\mathbb Z\), one has \(x^3+y^3+z^3=n\) if and only if there are
\(q\in E,\ T\in{\rm Mat}_3(E)\) satisfying
\[
 1\le\delta=Qq\le2239488\,n^2,\qquad
 TX=MT,\qquad T^*JT=\delta J,\qquad \det T=q\delta.                 \tag{1}
\]
Here \(T^*=\bar T^t\). The unitary matrix \(T/q\) over \(\mathbb Q(\omega)\)
has determinant \(\bar q/q\), and \(\bar q\) clears its inverse.
The allowed denominators depend only on \(n\).
The direction from (1) is immediate by taking determinants.

For the other direction put \(m=Qb\). We have \(b\ne0\) and \(n-x^3=em\).
Apply the [short lift](Dec26GridCriterion.lean) to \(y,z,x\). It gives \(B\in R\)
with \(b\mid B(x),\ NB=q b\), and \(q\) as above. All evaluations use the
basis \(1,\theta,\theta^2\). Set
\[
 g=\sigma^2B,\quad h=\bar g,\quad L=h g^\#,\quad
 P=\begin{pmatrix}
 \bar b&-\bar b\omega x&0\\0&m&0\\\bar\omega x&\omega x^2&1
 \end{pmatrix},\qquad Y=P C(L)
\]
where \(C(L)\) is the matrix of multiplication in the order
\((\theta,\theta^2,1)\).
Then \(Ng=qb,\ b\mid g(\omega x),\ \bar b\mid h(\bar\omega x)\).
We have \(L\bar L=\delta m,\ NL=q\delta b m\).
Since \(PX=MP,\ P^*JP=mJ,\ \det P=m\bar b\), and \(C(L)\) multiplies
the Hermitian pairing \([\theta^2]\bar u v\) by \(\delta m\), we get
\(YX=MY,\ Y^*JY=\delta m^2 J,\ \det Y=q\delta m^3\).

In fact \(T=Y/m\) is integral, even if \(b,\bar b\) share primes.
For \(a=L\theta^j=a_0+a_1\theta+a_2\theta^2,\ j=0,1,2\), we have
\[
       b\mid a_1-\omega x a_2,\qquad m\mid a(\bar\omega x).
\]
To see the first, use
\((\theta-\omega x)g^\#=0\bmod b\), by the adjugate formula at
\(n=(\omega x)^3\bmod b,\ g(\omega x)=0\bmod b\), multiply by \(h\theta^j\)
and take the coefficient of \(\theta^2\). The same adjugate identity
says \(g^\#\) is a multiple of
\(\theta^2+\omega x\theta+\bar\omega x^2\bmod b\), hence
\(b\mid g^\#(\bar\omega x)\).
For the second divisibility, multiply this with the divisibility by
\(\bar b\) of \(h(\bar\omega x)\). Evaluation at \(\bar\omega x\) is
multiplicative modulo \(m\), since \(m\mid n-x^3\).
These two divisibilities handle the first and last rows of \(Y\).

A size observation on paper is that \(\|T\|_\infty\asymp_n H\) is possible
for \(H=\max(|x|,|y|,|z|)\), and the lower bound holds for every (1).
Indeed \(1\le |b|\asymp_n H\) since \(x^3=n-eQb,\ |e|\le2|b|\).
The short lift gives \(B=O_n(H^{1/3})\) coefficientwise. Thus
\(C(L)=O_n(H)\), \(P/m=O_n(1)\). Conversely,
\(M^2=T X^2 J T^* J/\delta\) has entries \(x^2\) and \(Qb\).

## A single isotropic row

For \(u=r+s\theta+t\theta^2\in R\) write
\[
 u\bar u=f+d\theta+h\theta^2,\quad
 f=Qr+n{\rm Tr}(s\bar t),\quad d=nQt+{\rm Tr}(r\bar s),\quad
 h=Qs+{\rm Tr}(r\bar t),\qquad \Phi=\bar q Nu.
\]
The following is equivalent to representability by three signed cubes.
Choose \(q\) from the finite list (1), and \(u\in R\) subject to
\[
       h=0,\qquad d\ne0,\qquad \delta F(\Phi)=d^3,\qquad
       d^2\mid\Phi\text{ in }E.                                  \tag{2}
\]
Counting \(d\) as an extra scalar gives two quadratic equations, namely
\(h=0\) and the definition of \(d\), and one cubic equation, with the
nonzero and divisibility conditions. On the six integers alone the
equation involving \(d^3\) has degree six.

Indeed, for each ordered triple choose (1) and use the last row
\(v=(s,r,t)\) of \(T\). From \(TJT^*=\delta J\), the bottom right entries
of \(T X^j J T^*=\delta M^jJ\) for \(j=0,1,2\) give
\(h=0,\ d=\delta e,\ f=-d x\). We have \(e\ne0\) since \(n\) is a noncube.
The matrix with rows \(v,vX,vX^2\) has determinant \(-Nu\). Moving \(T\)
past \(X\) instead gives the same determinant as \(-e^2 b\det T\). Therefore
\(\Phi=d^2 b\), giving (2).

Conversely take \(b=\Phi/d^2=y+z\omega\) in \(E\). Then \(d=\delta F(b)\).
Taking cubic norms in \(u\bar u=f+d\theta\) gives
\[
 d^4Qb=Q\Phi=\delta(f^3+nd^3),\qquad
 f^3=d^3(y^3+z^3-n).
\]
Consequently \(d\mid f\) and \(x=-f/d\) completes the signed triple.

The divisibility in (2) is substantive. For instance
\(n=2,\ q=-\omega,\ (r,s,t)=(-3-3\omega,1-\omega,\omega)\) gives
\(h=0,\ d=2,\ f=3,\ \Phi=1+7\omega\), satisfying the displayed
equations without the divisibility. The global existence of (2) for
every admissible noncube remains open.

## Checks

The Lean proofs in namespace ThreeCubesResearch.QC.Sim use Lean 4.33.1.
The main statements report only propext, Classical.choice and Quot.sound.
The size observation and the numerical example above are separate from
these Lean statements.

* [Divisibility of all columns](Dec30QCOrbitIntegral.lean),
  [similitude](Dec30QCOrbitSim.lean),
  [ordered equivalence](Dec30QCOrbitIff.lean).
* [Last row](Dec30QCOrbitRow.lean), [cyclic determinant](Dec30QCOrbitCubic.lean),
  [exact extraction](Dec30QCOrbitExtract.lean), [recovery](Dec30QCOrbitDecode.lean).
* [Ordered lift, pointwise equivalence and the original universal equivalence](Dec30QCOrbitTest.lean)
  are ordered_test, found_iff and orbit_test_iff.

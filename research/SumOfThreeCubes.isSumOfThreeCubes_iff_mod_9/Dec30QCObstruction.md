# A forced denominator prime in the quintic chart

Use the [quintic section](Dec29AGIQuintic.md) with **both** parameters
free in \(\mathbb Q\). At level \(n\) put \(t=n\alpha^3\) and take
\[
       \frac{(X,Y,Z)(y,t)}{\alpha Q(y,t)},\qquad \alpha Q(y,t)\ne0 .
\]
For \(n=3\) one can require the denominator to avoid any prescribed
finite set of primes. Global integrality fails.

**Theorem.** At \(n=3\), if multiplying by a nonzero integer \(c\)
prime to three gives integral coordinates, there is a prime
\[
 p\equiv1\pmod 3,\qquad p\mid c,\qquad p\mid a^2+ab+b^2,\qquad
 3\notin\mathbb F_p^{\times3},\qquad y=a/b\quad\text{in lowest terms}.
\]
In particular this holds for the least positive denominator if the
three coordinates are integral at three. Also the chart has no
integral image at **any** level \(3c^3\) where \(3\nmid c\) and \(c\)
has no such prime divisor. This includes every \(3\cdot 8^d\),
\(d\ge0\), by rescaling \(\alpha\) by \(c\). All these levels have
integral triples outside the chart, for example \((c,c,c)\).

The proof below, including the necessary condition on the whole
three-adic residue class, is formalized in Lean. It concerns the
particular quintic chart, leaving the general existence question
open.

## 1. Clearing the chart

More generally take \(n=3m,\ 3\nmid m\), write \(\alpha=r/s\)
in lowest terms and suppose the chart after multiplication by \(c\)
gives integers \(i,j,l\). Write
\[
 u=a^3,\quad v=b^3,\quad d=u-v,\quad N=3mr^3,\quad
 h=9ab^2d(u^2-20uv-8v^2),\qquad z=ad.
\]
Here \(d\) denotes a difference, unrelated to the exponent above.
Let \(P\) be the real part of the norm in the quintic formulas.
Define
\[
 \begin{aligned}
 P_*&=b^{36}s^{15}P(y,t),&
 L_*&=b^{24}s^9 L(y,t),&
 Q_*&=b^{36}rs^{14}Q(y,t)=6hrs^5L_*.
 \end{aligned}
\]
These are integral polynomials. For coefficients \(p_i,l_i\)
in [Formula](Dec30QCFormula.lean), evaluated at \((u,v)\), define
\[
 \mathcal P(p_0,\ldots,p_5;z,N,s)=p_0s^{15}+p_1Ns^{12}
    +p_2N^2s^9+p_3z^3N^3s^6+p_4z^6N^4s^3+p_5z^9N^5.
\]
Then
\[
 P_*=\mathcal P(p_0,\ldots,p_4,64;z,N,s),\qquad
 L_*=l_0s^9+l_1Ns^6+l_2dN^2s^3+l_3d^4N^3 .
\]
The [integer equations](Dec30QCImage.lean) are
\[
  i^3+j^3+l^3=3mc^3,\qquad 2cP_*=(i-j)Q_*,
  \qquad (i+j)Q_*=72ch^3N(s^3-N)s^9.
\]
In particular \(3\mid i-j,\ 3\nmid i+j\) by cubes modulo nine.
Cancelling \(2c\) gives the [divisibility](Dec30QCDiv.lean)
\[
       3^e\mid h\quad\Longrightarrow\quad
       3^{3e+4}s^9\mid(i+j)P_* .                                    \tag{1}
\]

## 2. The test prime, including a pole of the scale

Suppose \(p\equiv1\bmod3\) divides \(a^2+ab+b^2\) and misses \(c\).
We show \(3m\) is a cube modulo \(p\). We have \(p\mid d\) and
\(p\nmid ab\). If \(p\nmid s\), reduction in \(2cP_*=(i-j)Q_*\) gives
\[
        0\equiv P_*\equiv -(2\cdot3^6)^3v^{12}s^9(s^3+N)^2\pmod p .
\]
Hence \(3m\equiv(-s/r)^3\bmod p\).

Suppose \(p\mid s\), and put \(g=\gcd(d,s)\), \(d=gD,\ s=gT\).
The displayed powers in \(P_*,L_*\) give \(g^9\mid P_*\),
\(g^4\mid L_*\) and \(g^{10}\mid Q_*\). Thus \(P_*/g^9\) is zero
modulo \(p\). Its reduction is the [factored expression](Dec30QCCusp.lean)
\[
        8N^2\big((aD)^3N+(9b^4T)^3\big)^2
             \big(8(aD)^3N-(9b^4T)^3\big).
\]
If \(3m\) is nonzero modulo \(p\), so is \(N\), and \(p\nmid D\)
by coprimality with \(T\). Either vanishing factor gives a cube
root of \(3m\). This proves the test.
[Root extraction](Dec30QCRoot.lean) and [prime test](Dec30QCPrime.lean)
include arbitrary common multiplicities.

## 3. The entire necessary three-adic congruence

We prove
\[
    3\nmid bs,\qquad 3\mid a+b,\qquad
    a^3s^3\equiv5(3mr^3+4s^3)b^3\pmod{81}.                           \tag{2}
\]
For a short account of the [comparison at three](Dec30QCSlope.lean),
put \(k=mr^3\), so \(N=3k\). Suppose \(3\mid s\). Then \(3\nmid k\).
In a polynomial of the displayed shape \(\mathcal P\), suppose the
last coefficient is a unit at three and the coefficient \(p_2\)
is a unit whenever \(3\mid z\). With \(g=\gcd(z,s)\), \(s=gT,\ z=gD\),
the quotient \(\mathcal P/g^9\) has valuation five if \(3\mid T\)
by the last term, and two otherwise by the \(p_2\) term. In the
second case \(3\mid g\), since \(3\mid s\). Thus divisibility by
\(3^6s^9\) after multiplying by a three-adic unit is impossible.

The [shift identities](Dec30QCShift.lean) first give
\(p_0,p_2\equiv-(u-v)^9(u+v)^3\bmod3\).
If \(3\nmid d\), then \(3\mid z\) implies \(3\mid a\) and
\(3\nmid b\), so the preceding comparison applies with (1) at \(e=2\).
Hence \(s\) is a unit and \(p_0\equiv0\bmod3\), giving \(3\mid a+b\).

If \(3\mid d\), write \(u=v+9w\) by lifting equal cubes modulo three.
Both \(a,b\) are units. Now \(3^7\mid h\) and
\[
 P_*=3^{18}\mathcal P(w_0,\ldots,w_4,64;aw,N,s),
\]
where the coefficients \(w_i\) are evaluated at \((w,v)\).
The new polynomial times \(i+j\) is divisible by \(3^7s^9\)
by (1). We have \(w_0,w_2\equiv v^3(w+v)^9\bmod3\), so the same
comparison forces \(s\) to be a unit and \(w\equiv-v\bmod3\).
Then \(v_3(w_0)=6,\ v_3(w_1)\ge5,\ v_3(w_2)\ge4,\ 3\nmid w_3\).
If \(3\mid k\), then \(27\mid k\) and the constant term gives
valuation six. Otherwise the cubic term gives valuation three.
This contradiction [excludes the branch](Dec30QCHigh.lean) and
[proves the first two conditions](Dec30QCThree.lean).

For the last one, use representatives of \(a/b\) and \(k/s^3\)
modulo \(3^{10}\), writing their cube and their value respectively
as \(-1+9w\) and \(M\). Equation (1) and the units \(b,s,i+j\)
force \(P\) at these arguments, with \(t=3M\), to vanish modulo
\(3^{10}\). Successive expansions give
\[
 \begin{array}{ll}
  P\equiv27(1-M^3)\pmod{81},\\
  M=1+3U & P\equiv729(1-U^3-w^3)\pmod{2187},\\
  w=1-U+3Z & P\equiv19683(1-U^3-Z^3)\pmod{59049}.
 \end{array}
\]
Each line permits the substitution in the next one. Therefore
\(Z\equiv1-U\bmod3\), giving (2). See the [polynomial remainders](Dec30QCResidue.lean)
and the [mark theorem](Dec30QCBall.lean).

## 4. Global obstruction

Now let \(m=1\). If \(9\mid a+b\), then \(27\mid a^3+b^3\).
Substitution in (2) forces \(9\mid 5r^3+7s^3\), impossible by
the cubes modulo nine and \(3\nmid s\).

On the other hand \(C=b+(a+b)\omega\), \(\omega^2+\omega+1=0\),
has norm \(a^2+ab+b^2\) prime to three, and its second coefficient
is divisible by three. If every split prime divisor of this norm
sees 3 as a cube, the [cubic reciprocity theorem](Dec26PrimaryReciprocity.lean)
for the singleton list \([3]\) forces the [ramified character](Dec26RamifiedSymbol.lean)
of \(C\) to equal one. This says \(9\mid a+b\). Thus there is a
split prime divisor where 3 is a noncube. By Section 2 it divides \(c\).

The [character calculation](Dec30QCSymbol.lean) and [final theorems](Dec30QCObstruction.lean)
finish the proof. The last file checks forced, unavoidable, no_three
and dyadic in namespace ThreeCubesResearch.QC. Its axiom checks report
only propext, Classical.choice and Quot.sound.

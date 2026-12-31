# Polar congruences from the possible minimum lengths

We use [Profile](Dec31FRProfile.md), including its subsequence
and limit notation. Write \(m=\lim(\log\|W\|)/T\), passing to
a further subsequence. Here \(m\) is an exponent and no extra
random multiplier is in use. For the base \(B=p^e\) let
\[
       \operatorname{ord}(x)=\nu_p(x)\log p/T
                \quad(x\in\mathbb Q_p),\qquad
       P=a/D,\qquad R=a-DU_p .
\]
Use order \(+\infty\) for zero, and minimum order of the
coordinates for a vector. Primes may vary with \(X\). In this
scale any fixed nonzero integer has order \(o(1)\). Put
\[
        f=\operatorname{ord}(W\cdot(P-U_p)),\qquad
        r=\operatorname{ord}(J(U_p)\cdot R).
\]
The initial step \(B=1\) will only use the plane conclusion
below, for any prime \(p\mid D\).

Fix \(s>\beta,\ t+s<1\). Outside finitely many \(s\) for a given
base, exactly one of the four terms of
\[
             \min\{\xi+s,\ \omega,\ (t+s+\rho)/2,\ 2(t+s)/3\}
                                                                    \tag{1}
\]
is strictly smallest, because their slopes differ. The last case
is excluded by Profile. The other three give the following.

* **Direction \(W\)**, if \(\omega\) is smallest.
  For \(B=p^e\) one has \(f\ge t-o(1)\).
  If \(p\mid D\) and \(t>0\) then \(\omega=t+m\).
* **Plane**, if \((t+s+\rho)/2\) is smallest.
  Take a shortest nonzero \(N_B\in K(B)\) perpendicular to \(W\).
  Let \(N_0\) be primitive on this line. For \(B=p^e\),
  \[
    f\ge t-o(1),\qquad r\ge t-\rho-o(1),\qquad
             \operatorname{ord}(R\times N_0)
                         \ge t+\operatorname{ord}(D)-o(1).        \tag{2}
  \]
  For \(B=1\), \(N_0=N_B\) up to sign and for every \(p\mid D\)
  \[
             \operatorname{ord}(a\times N_0)
                                \ge\operatorname{ord}(D)-o(1).    \tag{3}
  \]
* **Inherited minimum**, if \(\xi+s\) is smallest.
  For \(B=p^e\) there is a nonzero \(v'\in L(B)\) with
  \[
  \begin{gathered}
         \|v'\|\le X^{\xi+o(1)},\qquad
         \operatorname{ord}\big(v'\cdot(P-U_p)\big)\ge 2t-o(1),\\
             \xi<(2t-s)/3,\qquad r\ge t-\xi-o(1).
                                                                    \tag{4}
  \end{gathered}
  \]
  This case requires \(s<2t\).

## Obtaining a shortest direction with a known charge

In each of these cases take a typical \(G\) as in Profile.
Write \(\mu\) for (1). Then \(\mu<2(t+s)/3\), so
\(\lambda(BG)\le X^{-c}\) with a fixed \(c>0\), by the length
upper bound. This remains below the fixed threshold of
[Coherence, (3)](Dec31FRCoherence.md#the-test-and-the-rational-center)
after multiplying \(BG\) by any positive integer \(\le Y^{3000}\),
by lattice inclusion. With probability \(1-o(1)\) all these
multiples pass that test. Thus [Cross](Dec30SCritCross.md)
gives a shortest nonzero vector \(v\) at some \(q=BGd\),
\(d\le Y^{2500}\), whose charge at the minimizing representative
\(Z'_q\) agrees with \(v\cdot U_\ell\bmod\ell\) for every prime
\(\ell\le Y\). Its norm is at most \(Y^{2500}\) times the
shortest length at \(BG\), since \(dL(BG)\subset L(BGd)\).
Both norm and charge have polynomial size by the elementary
quadratic height bound. By Coherence we have
\[
       v\in L(BG),\qquad \|v\|\le X^{\mu+o(1)},\qquad
                        v\cdot Z'_q=v\cdot P\in\mathbb Z.         \tag{5}
\]
For \(B=p^e\), Taylor expansion at \(U_p\) gives in addition
\[
              \operatorname{ord}(v\cdot(P-U_p))\ge 2t-o(1).
                                                                    \tag{6}
\]
Indeed \(Z'_q\equiv U_p\bmod B\), so
\(B^2\mid 3J(U_p)\cdot(Z'_q-U_p)\), and multiplying a primitive
line vector by \(|n|\) puts it on the actual gradient line at
\(B\). We will choose a vector satisfying (5)–(6) deterministically
from the current product, independently of primes sampled later.

## Direction \(W\)

Let \(kW\) be a generator of this line in \(L(B)\), \(k>0\).
It also belongs to \(L(BG)\). Its logarithmic length is \(w\).
In this case the first lattice has a positive gap on the scale
\(T\) at typical \(G\). In detail, let
\[
       \nu=\min\{\upsilon+s,\ \rho,\ (\xi+s)/2,\ \omega/2,\
                             (t+s)/3\}.
\]
Then \(t+s+\nu>2\omega\) by the strict inequalities in (1)
and \(2\xi\le t+\upsilon\). The gap claim follows by Profile.
Thus (5) must lie on the same line, say \(v=k'W\) with
\(|k'|\le X^{\omega-m+o(1)}\le X^{t+o(1)}\). Using (6) gives
\(f\ge t-o(1)\).

If \(p\mid D\), the integer \(W\cdot P\) has valuation
\(\nu_p(n)+2\nu_p(D)\) because the content of \(J(a)\)
is prime to \(p\). For \(t>0\), \(f\ge t-o(1)\) implies
\(W\cdot U_p\) is divisible by \(p^{\nu_p(n)+1}\).
The primitive local gradient \(P_p\) has
\(\nu_p(P_p\cdot U_p)\le\nu_p(n)\). Hence the two primitive
vectors \(W,P_p\) cannot be proportional modulo
\(p^{\nu_p(n)+1}\), since any proportionality factor there
would be a unit. As \(kW\) belongs to \(L(B)\), necessarily
\(\nu_p(k)\ge e-\nu_p(n)\). This proves \(\omega=t+m\).

## The plane

In this case \(3\rho<t+s\). Thus (5) is exactly perpendicular
to \(N_B\). Indeed the dot product is divisible by \(BG\)
and has size \(X^{\rho+\mu+o(1)}=o(BG)\).
We need two independent vectors of this kind at nearby prefixes.

Take the sample sequence of Profile extended by
\(\lfloor T^{1/2}\rfloor\) more primes. The same conclusions
hold at both prefixes with probability \(1-o(1)\). In particular
the two shortest lengths have logarithms
\[
       (\log(BG)+l)/2+O(\log Y)
\]
with their respective \(G\), by (3) there and the strict margins.
For the first choice \(v_1\) in (5) we have \(v_1\not\parallel W\)
since \(\mu<\omega\). Conditional on this prefix, with probability
\(1-o(1)\) all the additional primes avoid a fixed nonzero
coordinate of \(W\times v_1\), by the same prime count as in
Profile. If \(v_2\) at the extended prefix were parallel to
\(v_1\), it would be zero modulo each additional prime, since
it belongs to the line of \(W\) there. Writing \(G'\) for
their product and \(G\) for the first prefix product,
\(v_2/G'\) would belong to \(L(BG)\). Its logarithmic length
would be at most
\[
       (\log(BG)+l)/2-(\log G')/2+O(\log Y),
\]
contradicting the first minimum. Here the allowed
\(Y^{2500}\) factor costs only \(O(\log Y)\).
Thus we may use independent \(v_1,v_2\) satisfying (5), and
(6) when applicable, in the same planar lattice
\[
                       L(BG)\cap N_0^\perp .
\]

The covolume of this planar lattice is \(BG\|N_B\|\).
For a proof let \(c\) be the positive content of \(N_B=cN_0\),
changing the sign of \(N_0\) as needed.
The image of \(L(BG)\) under \(u\mapsto N_0\cdot u\) is
\((BG/c)\mathbb Z\). Indeed this image contains \(BG\mathbb Z\)
by primitivity, and \(c\) is the least positive integer whose
multiple of \(N_0\) belongs to \(K(BG)\). The least multiple
is unchanged from \(B\) because \(N_0\cdot W=0\). The spacing
of the planes is \(BG/(c\|N_0\|)\), and the full covolume is
\((BG)^2\), proving the assertion.

Consequently the span over \(\mathbb Z\) of the chosen two
vectors has index \(I\le X^{o(1)}\) in this planar lattice, by
the area bound \(\|v_1\|\|v_2\|\le X^{2\mu+o(1)}\) and
\(2\mu=t+s+\rho\). In particular for every integral
\(u\perp N_0\) the vector \(IBGu\) belongs to that span.

For \(B=1\), (5) gives \(IGu\cdot P\in\mathbb Z\). The primes
of \(G\) avoid \(D\). Taking \(u\) to be the cross products
of \(N_0\) with the coordinate vectors proves (3).
For \(B=p^e\), (6) applied to the span gives
\[
           \operatorname{ord}(u\cdot(P-U_p))\ge t-o(1)
                             \qquad(u\in\mathbb Z^3,\ u\perp N_0).
\]
Take \(u=W\) and again the coordinate cross products.
This gives the first and third bounds of (2).

Finally choose \(V\equiv cP_p\bmod B\) with \(N_0\cdot V=0\).
This is possible since \(c N_0=N_B\in K(B)\) and \(N_0\)
is primitive. Then \(IGV\) belongs to the span. By (6)
\(\operatorname{ord}(V\cdot R)\ge 2t-o(1)\). Reducing modulo
\(B\) and using \(\operatorname{ord}(c)\le\rho+o(1)\) gives
the remaining bound \(r\ge t-\rho-o(1)\).

## The inherited minimum

We show that (5) can be taken with \(G\mid v\) coordinatewise.
If \(2\xi<t+\upsilon\), then
\(t+s+\nu>2(\xi+s)\), since the other terms are strict by
(1). As in the case of \(W\), the gap on the scale \(T\)
makes \(v\) parallel to a fixed shortest vector \(v_B\in L(B)\),
using \(G v_B\in L(BG)\). Now \(v_B\not\parallel W\) by
\(\xi+s<\omega\). With probability \(1-o(1)\) every sampled
prime avoids some fixed nonzero coordinate of \(W\times v_B\).
This forces \(G\mid v\).

Otherwise \(2\xi=t+\upsilon\) by (1) of Profile. Take a fixed
shortest nonzero \(u_B\in K(B)\). The strict inequalities give
\(\upsilon+s<\rho\), so \(u_B\cdot W\ne0\), and
\[
          \upsilon+s+\xi+s=3\xi+2s-t<t+s .
\]
Since \(G u_B\in K(BG)\), its dot product with \(v\) is
divisible by \(BG\) and smaller in absolute value. Therefore
\(u_B\cdot v=0\). Again we may take all the primes of \(G\)
to avoid \(u_B\cdot W\), forcing \(G\mid v\).

Cancel \(G\), coprime to \(p\), from (5)–(6). This gives
\(v'=v/G\) with the first line of (4). The inequality for
\(\xi\) is immediate from (1). As \(v'\equiv cP_p\bmod B\),
reducing \(v'\cdot R\) modulo \(B\) gives
\(\operatorname{ord}(cP_p\cdot R)\ge t-o(1)\).
The common power of \(p\) in \(c,B\) divides all coordinates
of \(v'\) and has order at most \(\xi+o(1)<t\). This proves
the last assertion of (4).

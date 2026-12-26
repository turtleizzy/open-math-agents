# Integer coordinates with simultaneous denominator restrictions

Write \(L=\log X\). There are absolute \(c,c',C>0\) with the following property. Apart from \(O(Xe^{-c'\sqrt L})\) exceptions among the admissible integers \(0<|n|\le X\), at least
\[
              X^{1/3}e^{-C\sqrt L}
\]
different integers \(z\) with \(2X^{1/3}\le |z|\le 3X^{1/3}\) admit a rational pair \(x,y\) with \(x^3+y^3+z^3=n\). **The same pair** has common reduced denominator \(d\) with these properties.

* No prime \(q\le c\sqrt L\) divides \(d\), subject to the following two exceptions.
* At \(n\equiv\pm3\bmod9\) there may be one factor of three, but \(9\nmid d\).
* At \(n\equiv\pm3\bmod7\) there is no restriction at seven.

Every chosen slice has integral points at every finite place. The rational pair can be taken of **least denominator** on the selected slice. At \(n\equiv\pm3\bmod9\) the residual is a signed prime, and the rank input is the published Dasgupta–Voight theorem. The proof for all the other admissible classes uses a product of two primes and uses [finiteness of Tate–Shafarevich groups over the rationals](Dec26IntegerCoordinateBSD.md) **as an external theorem**. The estimates are asymptotic and ineffective. No pointwise conclusion at a given integer such as 114 follows.

The novelty relative to the [earlier prime-shift estimate](sylvester_integral_coordinate.md) is that one enforces conditions on the denominators of actual rational pairs. The growing set of primes and the sharper exceptional-set estimate require a separate analytic argument. This is a paper proof. The links distinguish the arithmetic steps checked in Lean from the external inputs.

## Prime residuals in the classes \(n\equiv\pm3\bmod9\)

Use \(p\equiv7\bmod9\) prime. For a rational pair on \(x^3+y^3=p\) of least denominator \(d\), one has
\[
 \begin{aligned}
 2\mid d &\ \Longleftrightarrow\ 2\text{ is a cube modulo }p
           \ \Longleftrightarrow\ p=u^2+27v^2\text{ for some integers }u,v,\\
 9\mid d &\ \Longrightarrow\ 3\text{ is a cube modulo }p,\\
 q\mid d,\ q\ne3,p,\ p\text{ a cube modulo }q
          &\ \Longrightarrow\ q\text{ is a cube modulo }p
 \end{aligned}
\]
for primes \(q\). The hypothesis on \(p\bmod q\) is automatic at \(q\equiv2\bmod3\).

These implications, with the existence of a rational pair kept explicit, are [checked in Lean](Dec26Image63Prime.lean). For the actual prime selection we insist that 3 be a noncube modulo \(p\). Then the pair exists by [Dasgupta–Voight, Theorem 1.2.1](https://arxiv.org/pdf/1707.05874#page=1), which gives rank one. To see the exact condition at two take the common denominator to be minimal among all rational pairs. The [two implications involving the quadratic form](Dec26Image63Minimum.lean) use both descent and [the previous obstruction](Dec26DyadicObstruction.md).

Here are details of the arithmetic. Let \(\omega^2+\omega+1=0\) and \(R=\mathbb Z[\omega]\). Call an element primary here when its norm is prime to 3 and its \(\omega\)-coefficient is divisible by 3. If \(a^3+b^3=p d^3\) is primitive and minimal, then \(a,b\) are coprime. Denote \(a^2-ab+b^2\) by \(Q\).

* When \(3\nmid a+b\), take \(C=-b+(a-b)\omega\), so \(N(C)=Q\). The prime \(p\) must divide \(Q\) by the [three-unit descent](InertResidualDescent.lean). Consequently \(N(C)=pw^3,\ a+b=u^3,\ d=uw\).
* When \(3\mid a+b\), put \(s=(a+b)/3,\ C=a-s+s\omega\). One gets \(N(C)=Q/3,\ s=3v,\ d=3d_1,\ N(C)v=pd_1^3\), with coprime factors on the left. If \(p\nmid N(C)\), the primary factor \(C\) is a cube \((r+l\omega)^3\), since it is coprime to its conjugate and its norm is a cube. Then \(v=rl(r-l)=p h^3\). The pairwise coprime factors have one factor \(p\) times a cube and two cubes. The relation \(l+(r-l)=r\) recovers a two-cube pair with denominator at most \(|h|<d\). This is the [descent at three](Dec26Image63Descent.lean). Thus \(N(C)=pw^3,\ s=3u^3,\ d=3uw\).

In both cases, with \(\chi\) an Eisenstein-valued character of order three modulo \(p\), the Jacobi sum \(J=J(\chi,\chi)\) is primary of norm \(p\), and \(C=J B^3\) after possibly replacing \(\chi\) by its inverse. Indeed all residual units with second coefficient divisible by three are signs. The [factorization](Dec26Image63Mark.lean) and [coefficient divisibilities](Dec26Image63Norm.lean) also show \(9\mid d\Rightarrow9\mid J_{\rm im}\). Here the coefficient of \(\omega\) in \((r+l\omega)^3\) is \(3rl(r-l)\), divisible by nine when \(3\nmid r+l\).

For \(m=(p-1)/3\) and \(g\) a generator of the nonzero residues, the [supplementary law at three](Dec26Image63Supplement.lean) follows from
\[
 J=2+3\sum_{i=1}^{m-1}\chi(1-g^{3i}),\qquad
 \prod_{i=1}^{m-1}(1-g^{3i})=m.
\]
The first equality uses the projector \(1+\chi+\chi^{-1}\) on units. In the second use the roots of \((T^m-1)/(T-1)\) at \(T=1\). On cube roots of unity the second coefficient is additive modulo three under multiplication. Therefore \(J_{\rm im}/3\equiv-\chi(3)_{\rm im}\bmod3\), since \(3m=-1\bmod p\). In particular \(9\mid J_{\rm im}\) is equivalent to \(\chi(3)=1\).

At \(q\ne p,3\), write \(f\) for a reduction of \(R\) at \(q\). For inert \(q\), the [twofold Frobenius identity](Dec26CubicReciprocity.lean) is \(f(J)^{(q^2-1)/3}=f(\chi(q))\). Such \(q\mid d\) divides \(u\), and \(C^2\) then reduces to a nonzero rational residue. This forces \(\chi(q)=1\). At split \(q\) the [onefold identity](Dec26Image63Split.lean) is
\[
        f(\chi(q))\,\big(p f(J)\big)^{(q-1)/3}=1.
\]
Take a reduction with \(f(C)\ne0\). If \(q\mid u\) then \(f(\overline C)=\pm f(C)\), so \(p f(C)\) is a cube by the norm identity. If \(q\mid w\) then \(f(\overline C)=0\). In the first case of the descent \(C+\overline C=-u^3\), in the second \(C-\overline C=(-\sqrt{-3}\,u)^3\), with \(\sqrt{-3}=1+2\omega\). Thus \(f(C)\) itself is a cube, and \(p f(C)\) is a cube under the hypothesis on \(p\). The same holds for \(p f(J)\) by division by \(f(B)^3\). Reduction is faithful on the three cube roots of unity. This proves the [local implication](Dec26Image63Local.lean), since the [kernel of \(\chi\)](Dec26Image63Kernel.lean) on units consists of the cubes.

## Two prime factors and integrality at three

Take distinct odd primes \(\ell\equiv5\bmod9,\ p\equiv7\bmod9\) with \(\ell\) a noncube modulo \(p\). Let \(D=\ell p\equiv8\bmod9\). The Fermat curve of level \(D\) has root number \(-1\) by [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13). As in the [integer-coordinate rank argument](Dec26IntegerCoordinateBSD.md), three-isogeny parity and the external finiteness theorem give positive rank. We use only the resulting existence of a rational pair in the rest of the arithmetic.

**Claim.** For every least denominator \(d\) of such a pair, \(3\nmid d\). If \(q\ne3,\ell,p\) is a prime dividing \(d\) and \(D\) is a cube modulo \(q\), then
\[
        q\text{ is a cube modulo }p
            \quad\Longleftrightarrow\quad q\equiv\pm1\bmod9.       \tag{1}
\]

The [two-prime theorem checked in Lean](Dec26Image63TwoPrime.lean) proves (1) and the stronger test (1a) below. The [concentration step](Dec26Image63Concentration.lean) in the descent at three still works. Given pairwise coprime factors \(A+B=C_0,\ AB C_0=\ell p h^3\), if \(p,\ell\) divide different factors, reduction modulo \(p\) expresses \(\ell\) as a signed cube of a ratio of units. This is impossible. Thus again one factor absorbs the whole coefficient. Suppose \(3\mid d\). With the notation in the second descent case, \(\ell\nmid N(C)\) by primitivity, as \(\ell\) is inert. If \(p\nmid N(C)\), the same descent now gives a smaller denominator with coefficient \(\ell p\). If \(p\mid N(C)\), then \(N(C)=pw^3,\ C=J B^3\) up to the same choice of character, and \(\ell\mid s\). In particular \(C\) reduces to a nonzero rational residue at \(\ell\). The twofold identity gives \(\chi(\ell)=1\), again impossible. This [exclusion at three](Dec26Image63Product.lean) in fact only requires that \(\ell\) be inert, \(p\) split, and \(\ell\) a noncube modulo \(p\).

Thus \(3\nmid d\). Since \(D\equiv8\bmod9\), exactly one of \(a,b\) is divisible by 3, say \(b\). Now \(C=a+b\omega\) is primary. Use [the rotated element](Dec26Image63Twist.lean)
\[
            T=\omega C=-b+(a-b)\omega,\qquad
            T+\overline T=-(a+b).
\]
The factors \(a+b,N(C)\) are coprime, and \(\ell\mid a+b\). If \(p\nmid N(C)\), then \(C=B^3\) and \(T^2\) reduces to a nonzero rational residue at \(\ell\). This would make \(\omega\) cubic in \(\mathbb F_{\ell^2}\), impossible since \(9\nmid \ell^2-1\). Therefore
\[
          N(C)=pw^3,\qquad a+b=\ell u^3,\qquad
          d=uw,\qquad C=JB^3.
\]
At an inert \(q\mid d\), \(T^2\) again reduces to a nonzero rational residue, giving
\(\chi(q)=\omega^{-(q^2-1)/3}\) by twofold Frobenius. At a split \(q\mid d\), choose \(f(T)\ne0\). If \(q\mid u\), the trace is zero, and \(p f(T)\) is a cube as in the prime case. If \(q\mid w\), then \(f(T)=-\ell u^3\), so \(p f(T)=-D u^3\) is a cube by assumption. The onefold formula now gives \(\chi(q)=\omega^{(q-1)/3}\). These two formulas prove (1). Put \(E(q)=(q^2-1)/3\) for \(q\ne3\). Both [local calculations](Dec26Image63Rotated.lean) give \(\omega^{E(q)}\chi(q)=1\) with the **same** choice of \(\chi\), since \(E(q)+(q-1)/3\) is a multiple of 3 for split \(q\). The inert calculation also applies to \(\ell\) because \(\ell\mid a+b\). Hence \(\chi(\ell)=\omega\), as \(E(\ell)\equiv2\bmod3\). This proves the sharper restriction
\[
                  q\ell^{E(q)\bmod3}\text{ is a cube modulo }p.       \tag{1a}
\]
In particular either a cube or the appropriate noncube class of 2 modulo \(p\) prevents a factor of two in this family.

## Choosing the coordinate classes

Write \(H=\sqrt{\log X}\), and set \(B_0=cH\) with \(c>0\) sufficiently small. For \(n\equiv\pm3\bmod9\) choose \(s=\pm1\) so \(sn\equiv6\bmod9\), and put \(h=1\). In the other admissible classes choose \(s\) with \(sn\equiv0,7,8\bmod9\), and set \(h=\ell\), choosing \(\ell\equiv5\bmod9\) prime in \([L^2,2L^2]\) with \(\ell\nmid n\). The prime number theorem in this fixed progression supplies more primes than can divide \(n\).

Use the residual \(D=sn+v^3=hp\), and set \(z=-sv\). The desired sign of the two companions is then \(s\). Choose \(v\) in one class \(r\bmod M\), with
\[
                  M=9h^2\prod_{\substack{q\le B_0\\q\ne3}}q,
\]
where the product runs over primes. Work throughout with sufficiently large \(X\). Require \(D\equiv7\bmod9\) for \(h=1\), and \(D\equiv8\bmod9\) for \(h=\ell\), using cube residues \(0,\pm1\). At \(\ell\) in the second case choose exactly valuation one in \(D\) by lifting its simple root. At each tested prime \(q\ne3\), choose \(v\) with \(D\) a nonzero cube modulo \(q\), except that when \(q=7\) and \(n\equiv\pm3\bmod7\) require \(D\equiv\pm2\bmod7\).

Here is why these conditions are simultaneously possible. Inert primes have bijective cubing. For split \(q\ge13\) use \(sn=x^3+(-v)^3\) with \(x\ne0\) modulo \(q\). When \(q\mid n\), take \(x=v=1\). Otherwise the Hasse bound leaves at least \(q+1-2\sqrt q-6>0\) points after removing the points at infinity and those with \(x=0\). Modulo seven add \(0,\pm1\) to \(sn\) to reach \(\pm1\) whenever possible, and otherwise reach \(\pm2\). CRT finishes the selection. The [local Fermat argument](fixed_coordinate_rank.md) gives integral pairs over every \(\mathbb Z_q\) for all selected values \(D\).

In the prime case require all primes \(q\le B_0\), including 3, to be noncubes modulo \(p\). In the product case require \(\ell\) to be a noncube and, for \(q\le B_0,\ q\ne3\), require \(q\ell^{E(q)\bmod3}\) to be a noncube modulo \(p\). These choices are sufficient by the two arithmetic results.

## A uniform prime estimate with the cubic tests

The following proof provides the needed dependence on the growing set of tests. Choose a sufficiently small absolute \(b>0\), put \(R_0=\exp(bH)\), and then take \(c\) so small that \(M\le R_0^{1/1000}\) by the prime number theorem. On \(I=[X^{1/2},40X]\) let \(g(j)=\log j\) for prime \(j\equiv1\bmod3\) satisfying the prescribed cubic tests, and zero otherwise. Use one set of tests for each \(h\). Write \(\delta\) for the product of \(1/3\) over cube tests and \(2/3\) over noncube tests. In particular \(\delta=\exp(-o(H))\).

Put \(Q_0=3R_0\). There is at most one exceptional primitive real Dirichlet character \(\xi\) of conductor \(f\le Q_0\), with a real zero \(\beta\) in a fixed sufficiently short range \(1-\eta/H<\beta<1\). We take the character if it exists and omit its term otherwise. Define on \(I\)
\[
   g_0(j)=\delta\,1_{j\equiv1\ (3)}
       (1-\xi(j)j^{\beta-1})\prod_{q\le Q_0}\frac{1_{q\nmid j}}{1-1/q}.
\]
Extend both functions by zero outside \(I\). Uniformly for \(d\le R_0\), every residue \(a\bmod d\) and every subinterval \(I'\subset I\), one has
\[
        \left|\sum_{\substack{j\in I'\\j\equiv a\ (d)}}(g(j)-g_0(j))\right|
                 \ll X R_0^{-20}.                                \tag{2}
\]

To justify the prime side, intersect with \(j\equiv1\bmod3\), giving either an empty set or one class modulo \(d'=\operatorname{lcm}(3,d)\). Nonunit classes contribute zero. Over \(K=\mathbb Q(\omega)\), for each prime \(q\) in the tests use the cubic Hecke character of \(K(\sqrt[3]q)/K\). At either prime over a split rational prime \(j\) its value is one exactly when \(q\) is a cube modulo \(j\). For the test at \(q\ell^{E(q)\bmod3}\) use the product of the character at \(q\) with the indicated power of the one at \(\ell\). This is the Frobenius criterion, or follows by applying Frobenius to a cube root of \(q\). Use the projector \((1+\theta+\theta^2)/3\) and its complement. The resulting expansion has constant term \(\delta\), and absolute coefficient sum \(\exp(o(H))\).

All nonconstant products are nontrivial. The rational prime classes are independent modulo cubes in \(K\) by valuations, also at 3 where the valuation is two. The change from \(q\) to \(q\ell^{E(q)\bmod3}\) while retaining \(\ell\) is triangular with unit diagonal over \(\mathbb F_3\). The character \(\theta\) of any such product transforms to \(\theta^{-1}\) under conjugation, because the radicands are rational. Thus multiplying by any Dirichlet character of modulus \(d'\) composed with the norm still gives a **nonreal** character. Otherwise conjugation of the ideals would fix the square of \(\theta\) as well as inverting it. The finite conductors are sufficiently small. For example the relative discriminant of \(K(\sqrt[3]q)/K\) divides \((27q^2)\) by the power basis, and the conductor divides that discriminant. Multiplying all these moduli and \((d')\) has ideal norm \(\exp(O((b+c)H))\).

Apply [Kai, Theorems 2.3.1 and 2.3.2](https://arxiv.org/pdf/2209.11816#page=9) to these characters and use Dirichlet orthogonality for the class modulo \(d'\). There is no exceptional term for a nonreal character. The sum over rational primes is one half the sum over degree-one prime ideals, since the tests at both ideals agree. The degree-two terms cost \(O(\sqrt X\log X)\). Thus the nonconstant terms together contribute \(O(Xe^{-\kappa H})\) for an absolute \(\kappa>0\) provided \(b,c\) are sufficiently small. For the constant term apply the same prime theorem over \(\mathbb Q\) and [Page's theorem as stated by Drappeau–Fiorilli, Theorem 1.2](https://arxiv.org/pdf/2003.02201#page=2). Take the Page parameter for the imaginary part to be \(e^H\) and \(\eta>0\) an absolute constant sufficiently small. Zeros outside the designated range give at most \(O(Xe^{-\eta H/2})\) here. This leaves in a unit class \(a'\bmod d'\) the main term
\[
 \frac{\delta}{\varphi(d')}\int_{I'}
       \big(1-1_{f\mid d'}\xi(a')t^{\beta-1}\big)\,dt.
\]
The constants in the exponents can be taken independent of sufficiently small \(b\). Choose \(b\) small enough to absorb all these errors in (2).

For the model side, first distribute by classes modulo \(\operatorname{lcm}(d',f)\) if there is an exceptional character. In a unit class modulo this modulus the normalized sieve has mean the modulus divided by its totient, with total error \(O(X R_0^{-30})\) even after summing the classes. Indeed, sieve the primes not already in the modulus by elementary inclusion–exclusion truncated at adjacent even and odd integers near \(H\). The absolute boundary errors per class are \(O(Q_0^{H+2})=X^{b+o(1)}\), before the \(O(\log Q_0)\) Mertens normalization. The tail in the product is bounded by a constant times \((O(\log\log Q_0))^{\lfloor H\rfloor}/\lfloor H\rfloor!=\exp(-\Omega(H\log H))\). Partial summation accommodates \(j^{\beta-1}\). The character sum over unit lifts vanishes unless \(f\mid d'\) by primitivity. This gives the identical main term and proves (2).

## Transferring the estimate to integer coordinates

For each \(h,r\) put
\[
 c_n=(sn+r^3)/h,\quad P(m)=((Mm+r)^3-r^3)/h,\quad
 \mathcal I=\{m\in\mathbb Z:2X^{1/3}\le Mm+r\le3X^{1/3}\}.
\]
Use \(0\le r<M\). The polynomial is integral and \(c_n\) is integral for the selected classes. Its values \(c_n+P(m)\) lie in \(I\). Let \(T=|\mathcal I|\asymp X^{1/3}/M\).

For every selected \(n\),
\[
            \sum_{m\in\mathcal I}g_0(c_n+P(m))\ge T R_0^{-1/100}
                                                                    \tag{3}
\]
for sufficiently large \(X\). Indeed the arguments are \(7\bmod9\) and avoid every prime dividing \(M\). Outside \(M\) there are at most three roots modulo each sieving prime. Apply the same elementary inclusion–exclusion, now with boundary errors \(O((3Q_0)^{H+2})\), and product tail bounded using \(3\sum_{q\le Q_0}1/q\) in the factorial estimate. The normalized product is \(\gg(\log Q_0)^{-2}\) by Mertens. The exceptional factor is at least \(1-2^{\beta-1}\gg 1-\beta\gg_\varepsilon f^{-\varepsilon}\) by Siegel's theorem. Take \(\varepsilon=1/1000\). Together with \(\delta=\exp(-o(H))\) this proves (3).

Set \(U(\alpha)=\sum_{m\in\mathcal I}e(\alpha P(m))\), where \(e(t)=e^{2\pi i t}\). On the arcs
\[
        |\alpha-a/d|\le R_0/X,\quad 1\le d\le R_0
\]
modulo one, (2) and partial summation give \(|\widehat{g-g_0}(\alpha)|\ll X R_0^{-18}\). The arcs have measure \(O(R_0^3/X)\).

Off the arcs one has \(|U|\ll T R_0^{-1/20}\). Here are details retaining logarithmic losses. The leading coefficient is \(k=M^3/h\le R_0^{3/1000}\). Approximate \(6k\alpha\) within \(1/(d\lfloor T^3R_0^{-1/2}\rfloor)\) by a reduced fraction of denominator \(d\le T^3R_0^{-1/2}\). Necessarily \(d>R_0^{1/2}\), as division by \(6k\) would otherwise put \(\alpha\) on the arcs. Two ordinary Weyl differences and the geometric sum bound give
\[
 |U|^4\ll T^3+T\sum_{j\le T^2}\tau(j)\min(T,\|6k\alpha j\|^{-1}).
\]
Cauchy–Schwarz and \(\sum_{j\le T^2}\tau(j)^2\ll T^2(\log T)^3\) bound the sum by
\[
 \ll T(\log T)^{3/2}
      \left[(1+T^2/d)(T^2+dT)\right]^{1/2}.
\]
For the bracket, split into blocks of at most \(\lfloor d/2\rfloor\) consecutive integers. Within a block the residues on the circle are \(1/(2d)\)-separated. Summing the squared minimum gives \(O(T^2+dT)\) per block. This proves the stated minor arc estimate.

By Parseval, using \(\sum_j |g(j)-g_0(j)|^2\ll X(\log X)^2\), we obtain
\[
 \sum_{v\in\mathbb Z}\left|\sum_{m\in\mathcal I}(g-g_0)(v+P(m))\right|^2
          \ll XT^2 R_0^{-9/100}.
\]
Thus at most \(O(X R_0^{-7/100})\) shifts lose half of (3). For fixed \(s,h,r\) the map \(n\mapsto c_n\) is injective, and all choices of \(s,h,r\) together number at most \(R_0^{2/1000}\) for sufficiently large \(X\). This proves the exceptional-set estimate. Each prime counted has weight at most \(\log(40X)\), giving the asserted number of distinct \(z\).

The growing exclusion range gives no bound on the remaining denominator. In particular, the prime case is compatible with the [counting obstruction at this height](sylvester_integral_coordinate.md) to an integral pair.

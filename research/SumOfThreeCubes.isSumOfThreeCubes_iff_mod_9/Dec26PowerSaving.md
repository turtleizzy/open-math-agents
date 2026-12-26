# Power saving for coordinates with simultaneous denominator conditions

There are absolute constants \(b,\eta>0\) with the following property. Write \(L=\log X\). Apart from \(O(X^{1-\eta})\) exceptions among the admissible integers \(0<|n|\le X\), at least
\[
                       X^{1/3}\exp(-O(L/\log L))
\]
distinct integers \(z\) with \(2X^{1/3}\le |z|\le3X^{1/3}\) admit a representation \(x^3+y^3+z^3=n\) with \(x,y\in\mathbb Q\). For each such coordinate take a pair of **least common denominator** \(t\) on its slice. Then

* every prime \(q\le b\log X\) is absent from \(t\), subject to the next two exceptions,
* if \(n\equiv\pm3\bmod9\), one factor of 3 is allowed, with \(9\nmid t\),
* if \(n\equiv\pm3\bmod7\), there is no condition at 7.

All the selected slices have integral points over every \(\mathbb Z_q\). For \(n\equiv\pm3\bmod9\) the residual is a signed prime. For the remaining admissible classes it is a signed product of two primes.

This is a written argument strengthening [the previous frequency estimate](Dec26Image63Frequency.md). It uses the same Lean-checked arithmetic implications and rank inputs, including the external finiteness theorem **only in the two-prime case**. No Riemann hypothesis is required for the analytic estimate. The exceptional-set constant need not be effective. The conclusion does not control the size of the remaining denominator or give integer solutions at the exceptional levels.

The main analytic step replaces the primes by a finite sum of Ramanujan sums with a correction for each zero very close to one. A finite Dirichlet convolution gives a lower bound for the polynomial average of the model away from a power-saving exceptional set. We give the estimates in detail, since a sieve truncated at a fixed power cannot simply be substituted for the shorter elementary inclusion–exclusion in the previous proof.

## Parameters and choices

Take a sufficiently small fixed \(\kappa>0\), and set
\[
 R=X^\kappa,\qquad H=R^{100},\qquad Y=X^{1/10},\qquad
 B=b\log X,\qquad b=\kappa/10000 .
\]
We can take \(\kappa<10^{-6}\) throughout, decreasing it as needed for the zero estimates. All limits below hold with this choice fixed.

Use \(s,h\) as in [the coordinate selection](Dec26Image63Frequency.md). For \(n\equiv\pm3\bmod9\) take \(sn\equiv6\bmod9\) and \(h=1\). Otherwise take \(sn\equiv0,7,8\bmod9\) and \(h=\ell\) prime congruent to 5 modulo 9 in \([L^2,2L^2]\), with \(\ell\nmid n\). Such a prime exists by the fixed-progression prime number theorem. Use the slightly enlarged modulus
\[
             M=8\cdot9h^2\prod_{5\le q\le B}q\ \le R^{1/1000}
\]
with the product over primes. For \(v\equiv r\bmod M\) let \(D=sn+v^3,\ j=D/h,\ z=-sv\). Choose \(r\) so \(j\) is an integer congruent to 7 modulo 9, prime to \(M\), and \(D\) is a nonzero cube modulo every tested \(q\le B,\ q\ne3\), except that \(D\equiv\pm2\bmod7\) when \(n\equiv\pm3\bmod7\). At \(\ell\) use a simple root of \(D\equiv0\bmod\ell\) and choose a lift giving any desired nonzero \(j\bmod\ell\).

There are \(M\exp(-O(L/\log L))\) or more choices of \(r\). Indeed the small primes are soluble by the previous calculation. For large \(q\le B\) a positive fraction of the residues work, even with either prescribed quadratic sign of \(j\). For \(q\mid n\) this follows from cubing a unit. Otherwise the indicator of the allowed nonzero residue cosets of \(D\) expands in at most six multiplicative characters, extended by zero. Each nonprincipal complete sum on \(v^3+sn\) has modulus at most \(2\sqrt q\) by the Weil bound, since the polynomial has three distinct roots over the algebraic closure. Thus the count is at least \(q/6-O(\sqrt q)\). The single congruence modulo \(\ell\) costs only a power of \(L\).

As in the previous argument, for \(h=1\) require every \(q\le B\), including 3, to be a noncube modulo the prime \(j\). For \(h=\ell\) require \(\ell\) and every \(q\ell^{E(q)\bmod3}\) with \(q\le B,\ q\ne3,\ E(q)=(q^2-1)/3\), to be noncubes modulo \(j\). Write \(\delta=(2/3)^{\#\text{tests}}\). Both \(\delta^{-1}\) and any fixed constant raised to the number of tests are \(\exp(O(L/\log L))=R^{o(1)}\). Let \(g(j)\) be \(\log j\) on primes \(j\equiv1\bmod3\) passing all these tests in \(I=[X^{1/2},40X]\), zero elsewhere.

## A model for the primes

For \(f\ge1\), write
\[
 V_f(j)=\frac{f}{\varphi(f)}1_{(j,f)=1}
        \sum_{\substack{d\le Y\\(d,f)=1}}\frac{\mu(d)c_d(j)}{\varphi(d)},
 \qquad c_d(j)=\sum_{a\bmod d}^{*}e(aj/d).
\]
Here \(e(t)=\exp(2\pi it)\), and the star denotes units. There is a list of primitive Dirichlet characters \(\chi\) of conductors \(f\le3R\), complex numbers \(\rho=\beta+i\gamma\) with \(\beta>1-80\kappa,\ |\gamma|\le2H\), and coefficients \(|w|\le1\), with repetitions allowed, giving the model on \(I\)
\[
  g_0(j)=\delta\,1_{j\equiv1\ (3)}
       \left[V_1(j)-\sum_{(\chi,\rho,w)} w\,\overline{\chi(j)}j^{\rho-1} V_f(j)\right].
                                                               \tag{1}
\]
Set it to zero outside \(I\). For large \(X\) it satisfies

1. The list has at most \(R\) terms.
2. Except for at most one term, \(\sum |w|X^{(\beta-1)/2}\le1/100\). The possible exceptional term is a primitive real nonprincipal character \(\xi\) with one real zero, coefficient \(w=1\), and conductor tending to infinity if it occurs as \(X\to\infty\).
3. For every \(k\le R\), every residue \(a\bmod k\) and subinterval \(I'\subset I\),
\[
       \left|\sum_{j\in I',\ j\equiv a\ (k)}(g-g_0)(j)\right|\ll XR^{-40}.
                                                               \tag{2}
\]
4. \(\sum_{j\in I}|g-g_0|^2\ll X^{1+o(1)}\).

### Prime sums and the sparse correction

We use classical analytic estimates for primitive finite-order Hecke characters over \(\mathbb Q\) and \(K=\mathbb Q(\omega)\), with \(\omega^2+\omega+1=0\). Here are the precise inputs.

* For either field the total number of zeros with \(\Re\rho>1-u,\ |\Im\rho|\le2H\) among primitive characters of conductor norm at most \(R^{10}\) is
\[
                         \ll R^{A u}\qquad(0<u\le1/4)
\]
for some fixed \(A\). This is [Thorner–Zaman, Theorem 1.2](https://arxiv.org/pdf/1906.07717#page=3) with degree one. The archimedean parts of these characters have bounded conductor and they are trivial on the positive reals. Increase \(A\) to absorb the fixed field and the height \(2H\).
* For nonreal characters in these ranges there are no zeros with \(\beta>1-c_0/\log R\), for an absolute \(c_0>0\), by the classical [Hecke zero-free region](https://arxiv.org/pdf/2209.11816#page=8). For primitive Dirichlet characters of conductor at most \(3R\), decrease \(c_0\) and use [Page's theorem](https://arxiv.org/pdf/2003.02201#page=2). The only possible zero in this smaller region is one simple real zero of one real nonprincipal character. Its conductor eventually exceeds every fixed bound because the finitely many functions of bounded conductor are nonzero at 1 or have a pole there.

For a primitive character \(\psi\) in either field, summation of the prime ideal weights \(\psi(\mathfrak p)\log N\mathfrak p\) over norms in \(I'\) gives
\[
   1_{\psi=1}|I'|-
   \sum_{\rho}\int_{I'}t^{\rho-1}\,dt + O(XR^{-70}).               \tag{3}
\]
Here one retains the zeros with \(\beta>1-80\kappa\) up to a height between \(H\) and \(2H\) chosen for each primitive character. To detail the uniformity, use truncated Perron for \(-L'/L\) at endpoints rounded to half-integers, with real part \(1+1/\log X\). The absolute Dirichlet coefficients, indexed by rational integers, are bounded by \(2\Lambda(m)\) in these fields. Thus the truncation error is \(O(X\log^2 X/H)\), by splitting off integers between half and twice the endpoint and using a harmonic sum there. The local zero count in a unit band is \(O(\log X)\) up to \(2H+2\). In \(3/5\le\sigma\le 1+1/\log X\) the logarithmic derivative is a sum of the local pole and zero terms within one unit of the ordinate, up to \(O(\log X)\). For example, take the [completed logarithmic derivative and gamma estimates](https://arxiv.org/pdf/1502.05679#page=7), take real parts at \(2+it\) for the count and the bound on \(\sum_\rho(1+|t-\gamma|^2)^{-1}\), then subtract the identity at that point to handle distant zeros.

Choose horizontal lines of heights \(\pm T_\psi,\ H\le T_\psi\le2H\), with ordinates at distance \(\gg1/\log X\) from zeros, and a vertical line in \([3/5,2/3]\) at real distance \(\gg H^{-2}\) from the real parts of zeros up to \(2H+2\). The shifted integrals are \(O(X\log^2 X/H+X^{2/3}H^2\log^2 X)\). Crossed zeros outside the retained range cost \(O(X^{1-80\kappa}\log^2 X)\) by the local count and the factor \(1/\rho\). Endpoint rounding and prime powers are absorbed in (3). Dropping primes over any of the moduli below also fits this error. In applying (3), use the same height on every occurrence of one primitive character.

For a prime ideal of \(K\) above a rational prime \(j\equiv1\bmod3\), expand each noncube test by
\[
               (2-\theta-\theta^{-1})/3 ,
\]
where \(\theta\) is the cubic character for the corresponding rational radicand. The product is \(\sum_\theta a_\theta\theta\), with \(a_1=\delta,\ |a_\theta|\le\delta,\ \sum|a_\theta|=R^{o(1)}\). Indeed, the underlying rational primes are independent modulo cubes in \(K\) by valuations, including 3 with valuation two. The change to \(q\ell^{E(q)\bmod3}\) retaining \(\ell\) is invertible over \(\mathbb F_3\). The characters are those of the corresponding cyclic Kummer extensions, as in [the cubic test calculation](Dec26Image63Frequency.md). Their product conductors divide the product of the ideals \((27q^2)\) over the underlying primes, by the discriminants of the power bases. After twisting by a Dirichlet character of modulus at most \(3R\) via the norm, all conductor norms are \(\le R^{10}\).

Intersect the class \(a\bmod k\) with \(j\equiv1\bmod3\), obtaining either nothing or a class \(a'\bmod k'\) with \(k'=\operatorname{lcm}(k,3)\). A nonunit class contains no primes in \(I\). In a unit class the constant term of the expansion is handled over \(\mathbb Q\) by Dirichlet orthogonality and (3). Include in (1) all retained Dirichlet zeros of primitive characters of conductor \(f\le3R\) with \(w=1\). Only characters with \(f\mid k'\) enter that class sum.

For \(\theta\ne1\) use half the sum over prime ideals of \(K\), applying Dirichlet orthogonality to the norms. Both degree-one primes give the same full test, and degree-two primes cost \(O(\sqrt X\log X)\) times the coefficient norm. Every twist
\[
                         \psi=\theta\,(\chi\circ N)
\]
is nonreal. Conjugation of ideals inverts \(\theta\) and fixes the second factor, so \(\psi/\psi^{\rm conj}=\theta^2\) determines \(\theta\), and \(\psi^2=1\) is impossible. Two Dirichlet characters have the same lift exactly when they differ by the quadratic character modulo 3 or coincide, taking primitive associates. Indeed their ratio must be trivial at every unramified split prime, so Dirichlet's theorem forces it to be trivial on the classes \(1\bmod3\). The two representatives both occur modulo \(k'\) or neither does, since \(3\mid k'\). They agree on \(a'\), cancelling the factor \(1/2\). For each such lift occurring for some modulus \(k'\), choose one primitive representative \(\chi\) of conductor \(f\le3R\). Include the zeros of the primitive \(\psi\) in (1) with that \(\chi\) and \(w=a_\theta/\delta\). There is no multiplicity from varying \(k'\) or \(\theta\).

The list length is \(\ll R^{80 A\kappa}\). Off the possible Page term the weighted sum in property 2 is bounded by
\[
         \ll\sum_{m\ge1}\exp(A(m+1)c_0-mc_0/(2\kappa)),
\]
by grouping \(1-\beta\) in intervals of width \(c_0/\log R\). Both desired bounds follow for small enough \(\kappa\). We have obtained, in a unit class, the prime main term
\[
 \frac{\delta}{\varphi(k')}\left[|I'|-
      \sum_{f\mid k'} w\,\overline{\chi(a')}\int_{I'} t^{\rho-1}\,dt\right]
                                                               \tag{4}
\]
up to \(O(XR^{-60})\). In this display the sum runs over list entries satisfying the indicated divisibility.

### The model on progressions

For the \(V_f\) term, average \(\overline{\chi(j)} V_f(j)\) over a period on \(j\equiv a'\bmod k'\). The factors at primes dividing \(f\) have mean zero unless \(f\mid k'\), by primitivity and orthogonality on unit lifts. All \(d\) used in \(V_f\) are coprime to \(f\). For a prime \(q\nmid f\) contributing to \(d\), the mean of \(c_q\) is zero unless \(q\mid k'\). All squarefree divisors of \(k'\) are within the cutoff \(Y\). Thus, when \(f\mid k'\), the mean is
\[
   \overline{\chi(a')}\frac f{\varphi(f)}
      \prod_{q\mid k',\,q\nmid f}\left(1-\frac{c_q(a')}{q-1}\right)
   = 1_{(a',k')=1}\overline{\chi(a')}\frac{k'}{\varphi(k')}.
\]
This also covers \(V_1\) with the trivial character. Each normalized summand \(c_d/\varphi(d)\) is bounded by one, with period dividing \(df\) after including the character on the progression. Thus boundary error for an entry is \(O(X^{o(1)}fY^2(1+H\log X))\) by partial summation. Summing over the list gives (2) by (4), including the zero mean in nonunit classes. Finally \(|V_f(j)|\le X^{o(1)}\) on \(I\) uniformly. Indeed the sum of absolute summands is at most \(2^{\omega(j)}\prod_{q\le Y}(1+1/(q-1))\), with \(\omega(j)\) the number of distinct prime factors. Property 4 follows from property 2 and the single exceptional term.

## Polynomial averages and a finite inverse

Write
\[
    v=Mm+r,\quad c_n=(sn+r^3)/h,\quad
    P(m)=((Mm+r)^3-r^3)/h,\quad J(m)=c_n+P(m).
\]
Take \(0\le r<M\) and let \(\mathcal I\) comprise the integers \(m\) with \(2X^{1/3}\le Mm+r\le3X^{1/3}\). Thus \(T=|\mathcal I|\asymp X^{1/3}/M\), \(P\in\mathbb Z[m]\), and \(J(\mathcal I)\subset I\).

For each prime put
\[
 A_q(n)=
 \begin{cases}
  1/(q-1),&q\mid M,\\
  (1-\#\{u\bmod q:u^3=-sn\})/(q-1),&q\nmid M.
 \end{cases}
\]
Use the squarefree-supported multiplicative extension \(A_d(n)\), with \(A_1(n)=1\). This definition works for all \(n\), independently of the choice of \(r\). For permitted \(r\) we have
\[
    \mathbb E_{m\bmod d}\frac{\mu(d)c_d(J(m))}{\varphi(d)}=A_d(n).
\]
Indeed \(J(m)\) is always a unit at primes of \(M\), and outside \(M\) the substitution \(m\mapsto Mm+r\) is bijective. Put
\[
 S_f(n)=\sum_{d\le Y,\,(d,f)=1} A_d(n),\quad S(n)=S_1(n),\qquad
 L_f(n)=\prod_{q\mid f}(1+A_q(n)).
\]
We will use the following two bounds simultaneously for all \(f\le3R\) and all available \(M,s\), outside \(O(X^{0.98})\) levels:
\[
             S(n)\gg(\log X)^{-C},\qquad
             |S(n)-L_f(n)S_f(n)|\le X^{-1/100}.                 \tag{5}
\]
The positive constant \(C\) can be taken absolute.

Here is the finite inverse argument. Define \(B_e(n)\) multiplicatively with \(B_1=1\), \(B_{q^i}=0\) for \(i\ge1,\ q\mid M\), and otherwise by the formal series
\[
       \sum_{i\ge0}B_{q^i}(n)U^i=(1+A_q(n)U)^{-1/2}.
\]
Thus \(|B_{q^i}|\le|A_q|^i\) by the binomial formula. Since \(A_q=0\) at inert primes outside \(M\) and \(|A_q|\le2/(q-1)\) at the others, \(\sum_{e\le Y}|B_e|\ll(\log X)^C\) by the elementary Euler product bound. The Dirichlet convolution \(A*B*B\) is supported on squarefree divisors of \(M\), with value \(1/\varphi(d)\) there. As \(M\le Y\),
\[
 S(n)\left(\sum_{e\le Y}B_e(n)\right)^2-\frac{M}{\varphi(M)}
          =\sum_{\substack{d,e,l\le Y\\d e l>Y}} A_d(n)B_e(n)B_l(n).
                                                               \tag{6}
\]
Lean verifies the [coefficient bound and square identity](Dec26InverseSquare.lean), [Euler factors](Dec26InverseEuler.lean), [finite tail decomposition](Dec26InverseTail.lean), and [exact normalization and positivity criterion](Dec26InversePositive.lean). In that formalization the coefficient of \(U^i\) is \(\binom{2i}i(-A_q)^i/4^i\), and the identity holds for any real prime weights with \(A_q=1/(q-1)\) at primes of \(M\). The estimates below are on paper.

The square on the left will ensure the **sign** of \(S\). The difference \(L_fS_f-S\) is also a tail, of the terms \(A_d A_e\) with \(d\le Y,\ (d,f)=1,\ e\mid\operatorname{rad}(f),\ de>Y\).

For either tail its mean square over \(|n|\le X\) is
\[
                     \ll X^{o(1)}(Y^{-1/2}+Y^6/X).               \tag{7}
\]
To see this, expand the square, replacing each average by a complete average modulo \(\operatorname{rad}(d e l d'e'l')\le Y^6\) (take \(l=l'=1\) in the second tail). In either tail the total contribution of incomplete periods is bounded by \(O(Y^6/X)\) times the square of the sum of the supremum norms, which is \(X^{o(1)}\) by the same Euler products. The complete averages factor into local ones. A prime outside \(M\) occurring exactly once gives zero, because the mean number of roots of \(u^3=-sn\) over \(n\bmod q\) is one. For the surviving terms use \(1<(d e l d'e'l')^{1/4}Y^{-1/2}\) and sum the nonnegative majorants without the size constraints. At \(q\nmid M\) the total local exponent is zero or at least two. For \(q\ge7\) the local bound is
\[
             1+\sum_{i\ge2}\binom{i+5}{5}
                       (2q^{1/4}/(q-1))^i=1+O(q^{-3/2}).
\]
Smaller primes outside \(M\) contribute one. At \(q\mid M\) all powers in play are squarefree in each variable, giving at most \((1+q^{1/4}/(q-1))^6\). The product over \(q\mid M\) is \(X^{o(1)}\), by bounding the local factors by \(q^\epsilon\) above a constant threshold for every \(\epsilon>0\). This proves (7).

Chebyshev's inequality at threshold \(X^{-1/100}\), summed over the \(\ll R(\log X)^2\) choices, bounds the number of failures by \(X^{0.97+\kappa+o(1)}\). Outside these failures the first term on the left of (6) is at least \(1-X^{-1/100}\). Its square factor is nonnegative and at most a power of \(\log X\). This proves (5).

### Estimating the corrections on the same slice

For a character \(\chi\) in the list put
\[
   F_\chi=\frac f{\varphi(f)}\mathbb E_{m\bmod f}\overline{\chi(J(m))}.
\]
Its absolute value is at most \(L_f(n)\), by counting the proportion of units modulo each prime dividing \(f\). Since \(d\) in \(V_f\) is coprime to \(f\), the average of each term over \(m\bmod df\) factors. As before, summing incomplete periods and using partial summation gives
\[
 \sum_{m\in\mathcal I}\overline{\chi(J(m))}J(m)^{\rho-1}V_f(J(m))
  =F_\chi S_f(n)\sum_{m\in\mathcal I}J(m)^{\rho-1}
     + O(X^{o(1)}fY^2(1+H\log X)).                               \tag{8}
\]
Here \(J\) is increasing on \(\mathcal I\). The same calculation for the leading term gives \(T S(n)+O(Y^2)\). After summing (8) the total boundary error is \(o(TX^{-1/100})\). By (5) and property 2, the list excluding the possible exceptional term costs at most \(T(S+X^{-1/100})/100\) before the common factor \(\delta\).

Suppose that the exceptional character \(\xi\) occurs. Its conductor \(f\) has odd part squarefree and 2-part dividing 8.

* If \(f\nmid M\), some odd \(q\mid f\) lies outside \(M\), hence \(q>B\). At \(q\) the complete quadratic character average on \(J\) is \(O(q^{-1/2})\) by the same Weil bound, or zero when \(q\mid n\) by the odd exponent three. The unit proportion is at least \(1-3/q\). On multiplying local averages, \(|F_\xi|=o(L_f)\).
* If \(f\mid M\), the odd primes dividing \(f\) include an arbitrarily large one as \(X\to\infty\) along such cases. At that prime we can prescribe either sign, after fixing all other choices, as shown in the coordinate selection. If it is \(\ell\), use the lift modulo \(\ell^2\). At every factor of \(f\) the value of \(J\) modulo that factor is fixed throughout the progression, since \(f\mid M/h\). Choose \(\xi(J)=-1\). There are still at least \(M\exp(-O(L/\log L))\) choices of \(r\). Now \(F_\xi=-L_f\), and the sign of the exceptional contribution in (1) is favorable by (5).

We conclude, for each remaining class and level, that
\[
            \Re\sum_{m\in\mathcal I}g_0(J(m))
                 \ \ge\ \tfrac12\delta T S(n)
                 \ \ge\ T\exp(-O(L/\log L)).                    \tag{9}
\]

## Transfer to the primes

We recall the Fourier step to keep track of powers. Fix \(h,r,s\) and set \(U(\alpha)=\sum_{m\in\mathcal I}e(\alpha P(m))\). On the union of arcs
\[
               |\alpha-a/k|\le R/X,\qquad 1\le k\le R
\]
modulo one, (2) summed over classes and partial summation give \(|\widehat{g-g_0}(\alpha)|\ll XR^{-38}\). The arcs have measure \(O(R^3/X)\).

Off the arcs let \(K_0=M^3/h\le R^{3/1000}\) be the leading coefficient of \(P\). Dirichlet approximation gives coprime \(a,d\) with \(1\le d\le Q=\lfloor T^3R^{-1/2}\rfloor\) and \(|6K_0\alpha-a/d|\le1/(dQ)\). If \(d\le R^{1/2}\), dividing by \(6K_0\) puts \(\alpha\) on the arcs, since \(K_0 T^3\asymp X/h\) and \(h\le 2L^2\). Thus \(d>R^{1/2}\). Apply two Weyl differences. After grouping products \(j\ne0\) of the two shifts, use the pointwise multiplicity bound \(\tau(|j|)\ll T^{o(1)}\). In each block of length \(\lfloor d/2\rfloor\), the values \(6K_0\alpha j\) are separated modulo one by \(\ge1/(2d)\), since \(d\le Q\). Thus \(\sum_{1\le j\le T^2}\min(T,\|6K_0\alpha j\|^{-1})\ll (1+T^2/d)(T+d\log(2d))\). Including \(O(T)\) zero products, the bound for \(|U|^4\) is \(O(T^3+T^{1+o(1)}(1+T^2/d)(T+d\log(2d)))\). It follows that
\[
        |U|\ll T^{1+o(1)}(d^{-1}+T^{-1}+d/T^3)^{1/4}
             \ll T R^{-1/10}.
\]
Parseval and property 4 give
\[
 \sum_{u\in\mathbb Z}\left|
        \sum_{m\in\mathcal I}(g-g_0)(u+P(m))\right|^2
    \ll XT^2 R^{-1/5+o(1)} .
\]
Thus except for \(O(XR^{-1/6})\) shifts the real part in (9) loses at most half its lower bound. For fixed \(s,h,r\), the map \(n\mapsto c_n\) on the permitted levels is injective. Summing over at most \(R^{2/1000}\) choices and including the failures in (5) leaves \(O(X^{1-\kappa/8})\) exceptional integers.

For each other level, at least \(M\exp(-O(L/\log L))\) disjoint progressions each give at least \(T\exp(-O(L/\log L))\) coordinates, since a prime counts with weight at most \(\log(40X)\). This proves the claim with \(\eta=\kappa/8\) by [the prime](Dec26Image63Prime.lean) and [two-prime](Dec26Image63TwoPrime.lean) denominator implications and [the stated rank and local inputs](Dec26Image63Frequency.md).

The conclusion concerns actual rational pairs and one growing set of excluded denominator primes. For a fixed level, it gives no procedure to make the denominator one. Even on a selected slice, the least denominator may have untested prime factors of arbitrary size relative to the exclusion threshold.

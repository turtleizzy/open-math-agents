# Quintic numerator sections with a cubic denominator

Let \(n\ne0\) be an integer outside \(4,5\bmod9\), and write \(N=|n|\). Let \(\mathcal S\) be any set of \(m\) primes. There are polynomials \(X_i(T),D(T)\) over \(\mathbb Q\), with no common factor, satisfying
\[
 \sum_{i=1}^3 X_i(T)^3=T D(T)^3,\qquad
 (\deg X_1,\deg X_2,\deg X_3,\deg D)=(5,5,4,3).
\]
Their specialization at \(T=n\) is defined and integral at every prime of \(\mathcal S\), **simultaneously**. Its least positive common denominator satisfies
\[
                          q\ll N^3(1+m)^C.                           \tag{1}
\]
The exponent \(C\) is absolute and effective. Alternatively, for positive \(n\), we can require the specialized rationals \(x_1,x_2,x_3\) to satisfy
\[
       \min(x_3,x_2-x_3,x_1-x_2)>n^{1/3}/4,\qquad
       q\ll n^{14/3}(1+m)^C.                                         \tag{2}
\]
In particular one can take \(\mathcal S\) to include all the primes dividing \(6n\), and then enlarge it successively to get pairwise coprime denominators. Below we also count distinct denominators without small factors.

The degree-five construction includes \(3\parallel n\), improving the [two degree-nine sections](Dec29AGISplitSeven.md) in this respect. In the other noncube class of units at three it improves the degrees of the [sextic section](Dec29AGITwo.md). The size and prime avoidance bounds are independent of that comparison. For the positive chamber they improve the power \(17/3\) in the [split chart](Dec29AGISplitChart.md) when \(9\nmid n\). When \(9\mid n\) the last chart in that note already gives a better power. None of these assertions gives \(q=1\) for every prescribed \(n\).

At a mark with \(v_3(n)=1\) the numerator degree five is the smallest possible, and at this minimum the denominator degree three is the smallest possible. The [degree proof](Dec29AGIQuinticEdge.md) also establishes that a fixed quintic section has at most one three-adic ball of such integral marks. For the unscaled family below, the exact test for \(v_3(t)=1\) is \(y\equiv-1\bmod3\) and \(y^3\equiv5(t+4)\bmod81\), by Section 9 there. Negating the level and all coordinates handles the other sign.

## 1. The identity

Use independent variables \(y,t\) and write \(x=y^3\). Set
\[
\begin{aligned}
 H&=9y(x-1)(x^2-20x-8),\\
 b&=2x(x-1)^3t-2x^4+82x^3-855x^2+14x+32,\\
 d&=27xt(x-1)(x+2),\qquad a=2b-3d,\\
 c&=2b-81x(x^2-26x-2),\\
 e&=9x(2(x-1)^2t+2x^2-49x-34),\qquad
 f=27x(x^2-14x-14).
\end{aligned}
\]
The design comes from a norm over the rational function field. Write \(\theta^3=t,\ \pi^2=-3\) and use
\[
 F=1-\theta,\qquad G=a+b\theta+c\theta^2+\pi(d+e\theta+f\theta^2).
\]
A bar negates \(\pi\) and fixes \(\theta\). The cubic norm is
\(N_t(u+v\theta+w\theta^2)=u^3+tv^3+t^2w^3-3tuvw\).
Write
\[
 G\bar G=W_0+\theta W_1+\theta^2W_2,\qquad N_t G=P+3\pi J .
\]
Explicitly,
\[
\begin{aligned}
 W_0&=a^2+3d^2+2t(bc+3ef),\\
 W_1&=2(ab+3de)+t(c^2+3f^2),\\
 W_2&=b^2+3e^2+2(ac+3df),\\
 P&=a^3-9ad^2+t(b^3-9be^2)+t^2(c^3-9cf^2)\\
  &\hspace{16mm}-3t(abc-3(dec+dbf+aef)),\\
 J&=a^2d-d^3+t(b^2e-abf-ace-e^3+3def-bcd)+t^2(c^2f-f^3).
\end{aligned}
\]
The two crucial coefficient identities, checked by polynomial expansion, are
\[
           W_1=W_0,\qquad J=4H^3t(1-t).                              \tag{3}
\]
Thus \(FG\bar G=L+\theta^2 M\) with \(L=W_0-tW_2,\ M=W_2-W_0\), and taking norms gives
\[
                      L^3+t^2M^3=(1-t)(P^2+27J^2).
\]
Use the following four polynomials in \(y,t\).
\[
 X=9J+P,\qquad Y=9J-P,\qquad Z=-6HtM,\qquad Q=6HL.
\]
Indeed \(X^3+Y^3=54J(P^2+27J^2)\), whence
\[
      X^3+Y^3+Z^3=tQ^3,\qquad X+Y=72H^3t(1-t).                     \tag{4}
\]
In particular introducing the factor \(F=1-\theta\) in the first norm changes the pair sum by the explicit factor \(1-t\).

The parameter \(y\) is free. Each polynomial has degree at most \(36\) in \(y\), and \(Z,Q\) have degree at most \(34\). In \(t\) the degrees are \(5,5,4,3\) for generic \(y\). Here are coefficients used later, with \(B_0(t)=8t^2-11t+8\) and \(a_0(y)=a|_{t=0}\).
\[
\begin{aligned}
 X(y,0)&=a_0(y)^3,& Q(y,0)&=6H a_0(y)^2,\\
 X(0,t)&=32768 B_0(t),&
 [y^{36}]X&=8(t-1)^3B_0(t),\\
 [t^5]X&=(4x(x-1)^3)^3.
\end{aligned}                                                       \tag{5}
\]
These follow by retaining the relevant terms of the displayed formulas. For example \(c_t=4x(x-1)^3\), and the unique term of degree five in \(P\) comes from \(t^2c^3\). The coefficient of \(t^4\) in \(Z\) comes from \(12Ht^2bc\), since \(e\) has degree at most one and \(f\) is constant in \(t\).

There are only finitely many rational \(y\) with a degree drop or a common polynomial factor. In fact a common root in \(t\) must be \(0\) or \(1\) by (4) when \(H\ne0\). All the required nonvanishings hold for \(y=-2\), where a common constant rescaling at \(t=27w\) gives
\[
\begin{aligned}
 X'&=19683w^5-5103w^4+1971w^3-405w^2+27w-1,\\
 Y'&=9w(1-27w)-X',\\
 Z'&=9w(729w^3-135w^2+3w+1),\\
 Q'&=-1215w^3+198w^2-24w+1.
\end{aligned}
\]
We will always avoid the finite exceptional set.

## 2. Local choices

We specialize at \(y\) and \(t=n(r/s)^3\) with \(rs\ne0\) and then multiply the three rational coordinates by \(s/r\). First choose \(s=s_0\in\{1,3\}\) and a unit \(r\) at three. The following table gives the choices through a test on \(V=nr^3\).
In each row put \(V=j+lw,\ t=V/s_0^3\), and use the indicated rational \(y\).
The four polynomials
\[
            (s_0X,s_0Y,s_0Z,Q)/3^\nu
\]
in \(w\) have coefficients integral at three. The last is a nonzero constant modulo three.

| \(y\) | \(j\) | \(l\) | \(s_0\) | \(\nu\) |
|---:|---:|---:|---:|---:|
| \(-2\) | \(0\) | 27 | 1 | 24 |
| \(-2\) | \(-9\) | 27 | 1 | 24 |
| \(-2\) | \(-1\) | 27 | 1 | 22 |
| \(3\) | \(43\) | 81 | 3 | 6 |
| \(-1\) | \(12\) | 81 | 1 | 9 |
| \(2\) | \(30\) | 81 | 1 | 9 |
| \(1/2\) | \(-6\) | 81 | 1 | 9 |

The table is verified by substitution. Each admissible residue of \(n\bmod81\) has \(nr^3\equiv j\bmod l\) in some row with \(1\le |r|\le13,\ 3\nmid r\). For example at \(3\parallel n\), negate the level if necessary to have \(n/3\equiv1\bmod3\). Multiplication of \(n/3\) by the cubes \(1,(-2)^3,4^3\) reaches every lift of its residue modulo nine to one modulo 27. The last three rows cover the three possible classes modulo nine.

At two, take \(y=2\), with \(r,s\) odd. If \(n\) is even take any such \(r\). If \(n\) is odd impose \(n(r/s)^3\equiv3\bmod4\), possible since an odd integer is its own cube modulo four. The same coefficient check for \((X,Y,Z,Q)/2^\nu\) with \(t=j+lw\) works as follows.

| \(j\) | \(l\) | \(\nu\) |
|---:|---:|---:|
| 0 | 2 | 15 |
| 3 | 4 | 16 |

To vary \(y,r,s\), keep their specified residues modulo \(2^{30}\) and \(3^{30}\). For example at three the four polynomials
\[
       s^{15}X,\ s^{15}Y,\ s^{15}Z,\ r s^{14}Q
                   \quad\text{at }t=n(r/s)^3                         \tag{6}
\]
are integral polynomials in \(y,r,s,n\) by the \(t\)-degree bounds. At the prescribed values the last has valuation \(\nu+14v_3(s_0)\le24\), and the first three have at least that valuation. The same observation at two bounds the corresponding valuation by 16. This proves integrality on the indicated neighborhoods.

For \(5\le p\le19\), any prescribed \(s_0\) above is a unit modulo \(p\). Choose \(s\equiv s_0\bmod p\). For every residue \(n\), there are \(y\in\{2,\ldots,p-1\}\) and \(u\in\{1,\ldots,p-1\}\) for which \(Q(y,nu^3)\ne0\bmod p\). Take \(r\equiv s_0u\bmod p\). A complete finite check consists of substituting these displayed ranges into \(Q\), stopping for each \(n\) at the first successful pair.

The [exact verification script](Dec29AGIQuintic.py) carries out all three finite checks including the coverage modulo 81. Its coefficient test interpolates at \(w=0,\ldots,5\) using rational arithmetic, sufficient by the degree bound. It also verifies the nonvanishing at \(t=0,1\) for all the chosen parameters.

For each \(p\ge23\), first avoid the zeros in \(y\) of \(H(y)a_0(y)\), a polynomial of degree 22, nonzero modulo \(p\) by its leading coefficient. Then \(Q(y,0)\) is nonzero modulo \(p\). If \(s\) is fixed to a unit, keeping \(r\) a unit and \(Q(y,n(r/s)^3)\ne0\bmod p\) forbids at most ten residues in \(r\). If instead \(r\) is already fixed to a unit, the same upper bound holds for \(s\), since the polynomial \(s^9Q(y,n(r/s)^3)\) has nonzero leading coefficient.

## 3. Simultaneous specialization

Use the elementary [grouped inclusion-exclusion bound](Dec29AGIUniform.md#an-elementary-sieve) with the fixed pair of constants \(22,23\) in place of \(18,19\). Its only dependence on their values is through the absolute bound on the forbidden count and the upper bound \(22/23<1\) for the proportion excluded at one prime. Thus there are effective absolute \(c,C_0>0\) such that in any interval of length \(L\), for sufficiently large \(L\), we may impose a fixed residue at the primes through 19 as above and at most \(L^c\) further prime tests with at most 22 forbidden residues each. There remain \(\gg L/(\log L)^{C_0}\) integers. All further tests use primes at least 23. The same conclusion holds for intervals of lengths between any two fixed positive multiples of \(L\), decreasing \(c\) if necessary.

Write \(y=A/B\), with \(B>0\). In both constructions take \(B\asymp T,\ |A|\asymp T,\ |r|\asymp T\), with \(T\) sufficiently large, and impose the fixed local choices at the primes through 19 by CRT. We take \(B\) to be a unit there and choose \(A\) according to \(A\equiv B y\). One can avoid any finite exceptional list of ratios \(A/B\) by removing at most that many further values of \(A\) for each \(B\). The vector obtained by multiplying (6) by \(B^{36}\) is integral. Its last entry is a common denominator, of size
\[
   \ll T^{36}|r|\,|s|^5\big(|s|^3+N|r|^3\big)^3.                   \tag{7}
\]

For (1), take \(s=s_0\). Choose \(B\) in \([T,2T]\) coprime to all the primes of \(\mathcal S\). For each \(B\), choose \(A\in[T,2T]\) avoiding the forbidden \(y\)'s at all the larger primes of \(\mathcal S\) and coprime to \(B\). Then choose \(r\) in \([T,2T]\) with the required exclusions. Each stage is covered by the sieve if \(m\le T^\delta\) for a sufficiently small absolute \(\delta>0\), since \(B\) has \(O(\log T)\) prime factors. We get \(q\ll N^3 T^{46}\). Taking \(T\) a sufficiently large fixed power of \(2+m\) gives (1).

For (2) use a slightly different choice. At \(y=-6/5,\ t=-13/2\) the three ratios \(U=X/Q,\ V=Y/Q,\ W=Z/Q\) satisfy
\[
         U<V<W<0,\qquad 64\min(V-U,W-V,-W)^3>13/2 .
\]
These strict rational comparisons follow directly from the formulas, as checked in the script. Thus it is enough to keep \(A/B\) near \(-6/5\), take \(r<0\) with \(|r|\in[T,2T]\), and choose \(s>0\) with \(s/(|r|n^{1/3})\) near \((2/13)^{1/3}\). The factor \(s/r\) reverses the three inequalities. Each neighborhood can be taken fixed and open, so the intervals for \(A,s\) have lengths \(\asymp T,\asymp T n^{1/3}\) respectively. Choose \(B,A\) as before with this new interval for \(A\). Now choose \(r\) a unit at the primes in \(\mathcal S\), using the specified fixed residues at small primes. Finally impose the tests in \(s\), including its fixed residue \(s_0\) at the small primes. This gives \(q\ll n^{14/3}T^{51}\) by (7), as claimed.

In either construction, keeping \(A,B,r,s\) fixed while replacing \(n\) by \(T'\) in (6) yields the required rational section in \(T'\). The coefficients may be rescaled by a common constant. The observations after (5) give the exact degrees and exclude a common polynomial factor.

## 4. Counts of exact denominators

For any fixed \(\eta>0\) put \(T=N^\eta\). For \(N\) large enough depending on \(\eta\), and \(m\le T^\delta\) with \(\delta>0\) sufficiently small absolute, the following numbers of **distinct least denominators** can be obtained. All are coprime to \(n\) and to every prime in \(\mathcal S\), and all their prime factors exceed \(T^\delta\).
\[
\begin{array}{c|c|c}
\text{choice}& \text{upper bound on } q &\text{number of distinct }q\\ \hline
(1) & \ll N^3 T^{46} &\gg_\eta T^3/(\log N)^C\\
(2) & \ll n^{14/3} T^{51} &\gg_\eta n^{1/3} T^4/(\log n)^C .
\end{array}                                                       \tag{8}
\]
Here (2) still assumes \(n>0\). These coarse exponents are chosen to give a simple count without any assumption that the common denominator itself is reduced.

Include all primes \(\le T^\delta\) and all prime factors of \(n\) in the exclusion set. Require \(A,B\) coprime as before. With \(\alpha=A/B\) define the integer
\[
                  I=B^{12}a_0(\alpha).
\]
The excluded exceptional values of \(\alpha\) include those with \(I=0\) or \(A^3=B^3\). Impose these extra tests only at primes \(p\ge23\).

* Require \(r\) coprime at these primes to \(ABI\).
* Require \(s\) coprime at these primes to \(nABr(A^3-B^3)\), automatic if \(s=s_0\).
* At \(p\mid AB\) above 19 require
\[
       t\not\equiv1\bmod p,\quad B_0(t)\not\equiv0\bmod p,\qquad
       t=n(r/s)^3 .
\]
When \(s=s_0\) these conditions are imposed at the \(r\)-stage, and otherwise at the \(s\)-stage. At that stage the unit condition and the two additional polynomial tests forbid at most ten residues. Indeed the new polynomials have degrees at most three and six, with nonzero constant coefficients in \(r\) or leading coefficients after clearing powers of \(s\). No prime dividing \(AB\) is in the exclusion set at this step, since \(B\) is a unit there and \(H(A/B)\) must be a unit there too.

These requirements are therefore consistent with the sieve. The number of extra primes at each stage is \(O(\log(NT))\) as all the fixed quantities being factored have polynomial size. After decreasing \(\delta\) once this does not affect the stated estimates. The fixed residue at two forces \(v_2(A)=1\), the one at three forces \(v_3(A)\in\{0,1\}\), and \(A\) has no other prime factors through 19. Write \(A_*\) for its absolute value with all factors through 19 removed, and \(s_*\) similarly. Then \(|A|\asymp A_*,\ s\asymp s_*\), and \(r,B\) are already prime to all these small primes.

For the exact denominator \(q\), one has the divisibility
\[
                        A_* B^2 |r| s_*^5\mid q.                    \tag{9}
\]
Indeed these factors are pairwise coprime. It suffices to check that their product divides the integer common denominator in (7), and that the first numerator in \(B^{36}\) times (6) is nonzero modulo every prime in the product.

* The factor \(r\) occurs explicitly. At a prime dividing it, the first numerator reduces to \(s^{15} I^3\) by (5).
* The power \(s^5\) occurs because \(\deg_t Q=3\). At a prime dividing \(s_*\) the only surviving term of the first numerator comes from \([t^5]X\), multiplied by \(B^{36}n^5r^{15}\), nonzero by (5) and our exclusions.
* The power \(B^2\) occurs because \(\deg_y Q\le34\), and \(A_*\) divides the denominator because \(Q\) has a factor \(y\). For primes dividing either of them, use respectively \([y^{36}]X\) and \(X(0,t)\) in (5), which are nonzero by the extra tests.

This proves (9). For (1) the choices of \(B,A,r\) give \(\gg T^3/(\log T)^C\) tuples. For (2) there are additionally \(\gg_\eta n^{1/3}T/(\log n)^C\) choices of \(s\) for each. Every denominator obtained has \(O_\eta(1)\) divisors because the lower bound for its prime factors is a fixed positive power of \(N\), and its size is polynomial in \(N\). Thus (9) allows only \(O_\eta(1)\) tuples for each denominator, proving (8). In particular the coprime denominators asserted in the introduction can be taken arbitrarily large even for a fixed \(n\), by imposing the same extra tests in (1) and letting \(T\) grow. The \(r\) factor alone proves this.

## 5. Verification and remaining issue

[Dec29AGIQuintic.lean](Dec29AGIQuintic.lean) proves the norm computation, (3) and (4) over a commutative ring. The constants in the definitions \(A,B,C\) there are the expanded coefficients \(a,b,c\) in Section 1. [Dec29AGIQuinticMarks.lean](Dec29AGIQuinticMarks.lean) checks the seven specialized quintic identities after constant scaling and the coprimality of their denominators to three. Its theorem ThreeCubesResearch.AGI.QuinticMarks.allLevels proves that every admissible integer is a sum of three rational cubes with an integer common denominator coprime to three, by choosing one of these sections and scaling. The two files were replayed separately and their printed axiom lists use only propext and Quot.sound.

The identification of the specialized formulas with the family, the degree argument, the local coefficient tests for the full family, the sieve and the quantitative consequences are paper arguments with the finite checks in [Dec29AGIQuintic.py](Dec29AGIQuintic.py). The coprimality tests ensure integrality at the prescribed primes. They give no way to remove the remaining primes simultaneously, and (9) explains why that step would require different parameter choices from those used for the counting assertion.

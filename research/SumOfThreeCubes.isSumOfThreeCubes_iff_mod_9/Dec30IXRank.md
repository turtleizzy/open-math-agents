# A larger cube divisor on a positive-rank slice

Fix a nonzero signed level \(n_0\). Suppose

* \(n_0\) is \(0,\pm1,\pm2\bmod9\) and \(0,\pm1,\pm2\bmod7\).
* Either \(v_2(n_0)\not\equiv1\bmod3\), or the root number of \(x^3+y^3=|n_0|\) is \(-1\).

There are explicit rational polynomials \(Z,d,R\) integral on a progression, \(d,R>0\) there for large positive arguments, with
\[
 n_0=Z^3+\operatorname{sgn}(n_0)d^3R,\qquad
 d\asymp_{n_0}|Z|^{501/2041}.
\]
For each such specialization \(E_R:x^3+y^3=R\) has points over every \(\mathbf Z_p\) and positive odd rational rank. By changing the progression one may choose even rank instead when \(v_2(n_0)\not\equiv1\bmod3\). A further lift at a fixed prime gives an unbounded sequence with the stronger estimate
\[
              d\asymp_{n_0}|Z|^{3007/12246}.
\]
These are paper conclusions using external results. The polynomial congruences and integer branches below are verified in Lean.

The earlier [polynomial lift](Dec27GESplitInt.lean) gives a different divisor. Here the odd inert part of \(n_0\) is retained. Finding a second independent point as in [the Pell orbit](Dec29ICNPell.md) remains a separate question.

Replace \(n_0\) by \(n=|n_0|/8^{\lfloor v_2(n_0)/3\rfloor}>0\), which preserves the two residue tests and the root number. Restore the power of two by scaling \(Z,d\), and negate \(Z\) for negative levels. In the rest of the argument all formulas use the reduced positive \(n\).

## The first interpolation

Put
\[
 S(t)=-27n^2t^6,\quad q(s)=7s^2-26s+91,\quad
 H(s)=\frac{72^6-sq(s)^6}{(1-s)^3}\in\mathbf Z[s].
\]
The degree of \(H\) is ten. The identity \(q(s)+6s q'(s)=91(1-s)^2\) arranges a double zero of the derivative of \(tq(S(t))\) at every root of \(1-S(t)\). For an integer \(T\) chosen below, set
\[
 G=Tq(S(T))/36,\quad Z=-3nG^2/4,\quad m=n-Z^3.
\]
Two factorizations serve different purposes.
\[
  64m=n\big(64+3(3nG^3)^2\big),\qquad
  72^6m=n(1-S(T))^3 H(S(T)).
\]
The first controls inert primes and the second produces the initial divisor \(D=1-S(T)\). Its degree as a polynomial in \(T\) is six while \(Z\) has degree 26. We now force a further cube from \(H(S(T))\).

## The second interpolation

With integer parameter \(a\), write
\[
 w=63\cdot91^2a,\qquad t=72w,\qquad s=S(t),\qquad
 h=H(s)/72^6,\qquad j=1-s.
\]
Here \(h\) is integral since \(H(0)=72^6\) and \(s=72^6 S(w)\). Define
\[
 C=12\cdot91+h(7\cdot91j^3+12s q(s)),\qquad
 B=1+\frac{j q(s)h C}{72\cdot91^2},\qquad
 T=tB=63a\big(72\cdot91^2+j q(s)hC\big).
\]
For any integer \(P\mid h\) coprime to \(72\cdot91\),
\[
                          P^3\mid H(S(T)).
\]
Here is the computation in \(\mathbf Z/P^3\mathbf Z\). Put \(b=B-1,\ e=j^3h\), so \(b^3=h^3=e^3=0\). Then \(S(T)=sB^6\) and
\[
 \begin{aligned}
 Bq(sB^6)&=q(s)+91j^2 b-546sj b^2\\
         &=q(s)(1+e/6+7e^2/72).
 \end{aligned}
\]
The expression in parentheses is the inverse sixth-root series of \(1-e\) through order two. Since \(s q(s)^6=72^6(1-e)\), we get \(72^6-sB^6 q(sB^6)^6=0\). The factor \(1-sB^6\) is a unit. Indeed, \(H(s)=72^6h\) is nilpotent, \(H(1)=2^{15}3^9\cdot91\) is a unit and \(sB^6-s\) is nilpotent. Cancel \((1-sB^6)^3\) to prove the assertion. The same calculation in \(\mathbf Q[a]/(h^3)\) shows polynomial divisibility there.

The degree of \(B\) in \(s\) is 26. In particular the cubic \(7\cdot91(1-s)^3+12s q(s)\) has leading coefficient \(-553\). This gives
\[
 \deg_a T=157,\quad\deg_a Z=4082,\quad
 \deg_a D=942,\quad\deg_a h=60.
\]

## Three integral progressions

Use positive odd \(b_0\) and choose \(a\) according to the table. In every row \(G,Z\) are integers, \(21\mid Z\) and \(d=DP\) is coprime to \(42n\).

| Hypothesis | \(a\) | \(P\) | \(v_2(T)\) | \(v_2(m)\) |
|---|---:|---:|---:|---:|
| any | \(16 b_0\) | \(h\) | at least 4 | \(v_2(n)\) |
| odd \(n\) | \(b_0\) | \(h/4\) | 3 | 2 |
| \(v_2(n)=2\) | \(4 b_0\) | \(h\) | 2 | 0 |

For odd \(n,a\), the linear coefficient of \(H\) is \(-149927043529\equiv-1\bmod8\), so \(h\equiv4\bmod8\). Then \(4\mid C\) and \(72\cdot91^2+j q(s)h C\equiv8\bmod16\). For even \(a\), \(h\), \(C\), \(q(s)\) and the same numerator are all odd. In all rows \(63\mid T\), \(q(S(T))\) is odd and \(v_2(G)=v_2(T)-2\). The valuations of \(Z\) and \(m\) follow, using \(1+27u^2\equiv4\bmod8\) for odd \(u\) in the second row.

The congruence \(h\equiv1\bmod 9\cdot91^2 n\) follows from \(h=1+S(w)(H(s)-H(0))/s\). The table thus makes \(P\) odd and prime to \(72\cdot91n\). Also \(D\equiv1\bmod42n\). The second interpolation now yields \(d^3\mid m\) without any coprimality assumption between \(D\) and \(P\). Thus \(R=m/d^3\) is integral, and polynomial because \(h^3\mid H(S(T))\) in \(\mathbf Q[a]\). Positivity holds for large parameters. The exponent is \(1002/4082=501/2041\).

## Local pairs and rank parity

At every odd prime \(p\equiv2\bmod3\), the bracket \(64+3Y^2\) is nonzero modulo \(p\). A zero would imply \((Y+8)^3=(Y-8)^3\), contradicting injectivity. Thus \(v_p(m)=v_p(n)\), and every prime of \(d\) is \(1\bmod3\). At three \(m/n\) is a unit congruent to \(1\bmod9\). At both 7 and 9 we have \(m\equiv n\) and \(d^3\equiv\pm1\), so \(R\equiv0,\pm1,\pm2\). These are precisely the residues for integral local solubility at these places. At seven lift a nonzero smooth pair, using \((1,-1)\) at zero. At three choose \(x=0,\pm1\) so that \(R-x^3\equiv\pm1\bmod9\), a 3-adic unit cube by Hensel lifting after writing the cube root as \(\pm1+3u\) and dividing the equation by nine. At other primes dividing \(R\), lift \((1,-1)\). For primes \(2\bmod3\) use bijectivity on the residue field. For \(p\equiv1\bmod3,\ p\ge13,\ p\nmid R\), Hasse's bound gives more than three projective points on the smooth plane cubic, so an affine smooth point exists.

For the positive cube-free part \(\lambda\) of \(m\) (equally of \(R\)) let \(r\) count distinct prime divisors congruent to \(2\bmod3\). Let \(\tau=1\) for \(\lambda\equiv\pm1\bmod9\) or \(v_3(\lambda)=1\), and zero otherwise. The global sign is \((-1)^{r-\tau-1}\) by [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13). The value of \(\tau\) agrees with that for the cube-free part of \(n\), as \(m/n\equiv1\bmod9\) in \(\mathbf Z_3\) and 3-adic unit cubes are \(\pm1\bmod9\). All odd inert primes give unchanged contributions to \(r\). The first row therefore preserves the sign and either applicable alternative row reverses it at two. Choose the row with negative sign. The functional equation gives odd analytic rank, and [weak BSD over \(\mathbf Q\), external verification](https://math.mit.edu/~drew/openai-bsd/) gives positive odd rational rank.

## One additional split prime

Let \(F(a)=H(S(T(a)))\), of degree \(9420\). The polynomial \(H(S(t))\) in \(t\) has 60 distinct roots in characteristic zero. Indeed \(H(0)H(1)\ne0\), and at each root of \(H\) the derivative of \(s q(s)^6\) is \(91(1-s)^2 q(s)^5\ne0\). Composition with \(T\) uses at most 156 units of total multiplicity excess, the degree of \(T'\). Hence \(F\) has at least \(9420-2\cdot156\) simple roots. Pick a primitive integer irreducible factor occurring once. It is coprime over \(\mathbf Q\) to \(h\) and to \(D\), by the polynomial divisibility and \(H(1)\ne0\).

By Schur's theorem on prime divisors of polynomial values and exclusion of the finite resultant and coefficient exceptions, choose a prime \(p\nmid 2\cdot3\cdot7\cdot13n\) and a simple root of \(F\bmod p\) away from \(hD\). This prime must be split by the norm identity applied after imposing the row congruences. Lift the simple root to \(p^{3i}\). The Chinese remainder theorem allows an integer in the chosen table row with \(a\asymp p^{3i}\) realizing this lift. Now \(h\) is a unit at \(p\), so one may enlarge \(d\) to \(d p^i\) and divide \(R\) by \(p^{3i}\). Local solubility and rank are unchanged. Since \(|Z|\asymp p^{12246i}\) and the enlarged divisor is \(\asymp p^{3007i}\), the stated exponent follows.

## Verification and remaining problem

* [RankLift](Dec30IXRankLift.lean) checks the derivative identity, first interpolation, inert test and cube divisibility.
* [RankTwo](Dec30IXRankTwo.lean) checks the 2-adic branches of the first interpolation.
* [RankJet](Dec30IXRankJet.lean) proves the second interpolation in a general commutative ring with the stated unit and nilpotence assumptions.
* [RankTower](Dec30IXRankTower.lean) specializes the interpolation to integers, including the cube divisor, and checks the arithmetic of the exponents.
* [RankProgress](Dec30IXRankProgress.lean) proves the three rows with \(21\mid Z\), the exact 2-adic behavior of \(m\), coprimality with \(42n\), and \(d^3\mid m\).

The files were checked with Lean 4.33.1 and the printed theorems use only subsets of \(\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}\). Degree, asymptotic, prime lifting, local and elliptic arguments above remain on paper.

An integral pair for \(m\) is equivalent to a rational pair for \(R\) whose common reduced denominator **divides** \(d\). Positive rank gives rational pairs without this divisibility. No implication from the divisor's size to the required pair has been proved.

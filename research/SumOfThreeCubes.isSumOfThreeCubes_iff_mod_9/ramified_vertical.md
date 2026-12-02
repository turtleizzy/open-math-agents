# Canceling 27 for arbitrarily large third coordinates above each residual of 3-adic valuation one

For every integer \(D\equiv3,6\pmod9\) and every bound \(B\), there is an integer \(W\) divisible by three with \(|W|>B\) such that \(W^3+D\) is a sum of three integer cubes. In fact \(D\) has a single explicitly constructible Pell orbit of four-cube representations on which all four coordinate magnitudes tend to infinity. This holds for each individual \(D\).

For the denominator-cancellation problem, fix **any** primitive old input pair \((u+3d,6d-u)\) at 3 with \(3\nmid u\) and \(v_3(d)=1\). Its residual is \(D=d(u^2-3du+9d^2)\). Then \(D\equiv d\pmod9\) since \(3\mid d\) and \(u^2\equiv1\pmod3\). The construction gives arbitrarily large \(|W|\) on this same input pair, with both representations

\[
 27(W^3+D)=(u+3d)^3+(6d-u)^3+(3W)^3,\qquad W^3+D=X^3+Y^3+Z^3.
\]

All three outputs have the common nonzero residue required by the target. The old integral coordinate \(W\) cannot be retained, because the sum of two cubes cannot equal \(D\) even modulo nine. The conclusion varies \(W\); an independently specified \(W\) at the same input pair need not occur in this orbit.

## Four-cube seeds

Group a representation as \(D=a^3+b^3+c^3+e^3\), and put \(s=a+b>0\), \(h=c+e<0\). The constructions below ensure \(-sh\) is nonsquare for every nonzero multiple of three. Negating the four coordinates and interchanging the pairs preserves the conditions.

For odd \(D\), choose its sign so \(D<0\), and write \(D=6t+3\) with \(t<0\). Use Mordell's four linear forms in the order

\[
 (a,b,c,e)=(4-t,4-2t,t,2t-5).
\]

Then \(-sh=(8-3t)(5-3t)\) lies strictly between \((6-3t)^2\) and \((7-3t)^2\). [Mordell, *Note on the four integer cube problem*, ICM 1936](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1936.2/ICM1936.2.ocr.pdf#page=28)

For even \(D\), make \(D>0\). Set

\[
 M=4D+13,\quad T=(M^5-1)/12,\quad R=MT+2.
\]

Here \(M\equiv13\pmod{24}\), so \(T,R\) are odd. Choose the ordered pairs

\[
 (a,b)=((M^2+T)/2,(R-1)/2),\qquad
 (c,e)=((M^2-T)/2,(-R-1)/2).
\]

Their four cubes sum to \((M^6-12MT-13)/4=D\). With \(K=(M^2-1)/2\) and \(S=(T+R)/2\), one has \(s=K+S,h=K-S\). The inequalities \(M\ge17, T\ge M^3\) give \(0<K^2<2S-1\). Therefore \((S-1)^2<-sh=S^2-K^2<S^2\). [Seed identities and nonsquare certificates](RamifiedVerticalSeeds.lean)

## The orbit

Let \(v=|a-b|,r=|c-e|\). For \(D\equiv\pm3\pmod9\), exactly one of the four coordinates is divisible by three. The other three have the same nonzero residue modulo three. It follows that \((v,r)\ne(0,0)\). Existence of a nontrivial positive Pell unit at discriminant \(36(-sh)\), followed by squaring, gives integers \(p>1,q>0\) with

\[
 p^2-(-sh)q^2=1,\qquad (p,q)\equiv(1,0)\pmod6.
\]

Iterate \((v,r)\mapsto(pv-hqr,sqv+pr)\). It preserves \(sv^2+hr^2\) and both residues modulo six. Both entries are nonnegative and increase by at least one at each step. For any iterate \((V,R)\), form the four integers

\[
 (s+V)/2,\quad(s-V)/2,\quad(h+R)/2,\quad(h-R)/2.
\]

Their cube sum stays \(D\) by \(4(x^3+y^3)=(x+y)^3+3(x+y)(x-y)^2\). All four magnitudes grow without bound. Choose \(-W\) to be the unique coordinate divisible by three. [Pell orbit and vertical conclusion](RamifiedVertical.lean)

For each fixed nonzero \(D\) covered here the cube-free kernels of the resulting targets are also unbounded. Indeed for a given cube-free integer \(k\), an integer solution \(W^3+D=kb^3\) solves a binary cubic Thue equation if \(k\) is not a rational cube. If \(k\) is a cube, factor the difference of the two cubes to obtain a finite divisor problem. Each fixed \(k\) therefore admits finitely many \(W\). This consequence uses the classical finiteness theorem for Thue equations in addition to the Pell construction.

## Amplification for the opposite residue

Let \(D\equiv4\varepsilon\pmod9\), with \(\varepsilon=\pm1\). If there is a four-cube representation of \(D\) of height \(H\) with \(H^3>|D|\), sort the four signed coordinates and pair the two smallest and the two largest. The two pair sums are nonzero because all four coordinates are \(\varepsilon\) modulo three. They have opposite signs: if all pair sums were nonnegative, a possible negative entry would be canceled in magnitude by the second-smallest entry and the largest cube would be at most \(D\). Negating treats nonpositive pair sums. Here \(-sh\equiv2\pmod3\), hence is nonsquare.

Provided the sorted tuple is not \((a,a,b,b)\), the difference vector is nonzero and the same Pell iteration gives arbitrarily large witnesses \(W\equiv-\varepsilon\pmod3\) for \(W^3+D\equiv3\varepsilon\pmod9\). Thus a single sufficiently large four-cube solution with this mild restriction would handle all heights over a fixed denominator-three pair in the opposite-residue branch. The double-pair exception can occur only for even \(D\). Existence of the initial solution for every such \(D\) of the required binary form remains open.

The stronger fixed-pair construction realizes every prescribed multiple-of-three coordinate modulo every power of three and includes an exact rational-curve membership test. [Polynomial lifting theorem and verifier](ramified_vertical_lift.md)

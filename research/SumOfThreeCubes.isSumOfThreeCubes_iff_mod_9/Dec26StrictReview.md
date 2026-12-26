# Two ray ranks and simultaneous integrality on a fixed slice

Use the notation of [StrictThree](Dec26StrictThree.md). Thus \(D>0\) is cubefree, \(D\equiv\pm2\bmod9,\ D\ne2\), \(\eta^3=4D,\ K=\mathbb Q(\eta)\). All ray moduli are finite. The following refinements concern that same \(D\). They apply at a prescribed signed level \(n=z^3+\epsilon h^3D,\ h>0,\ \epsilon=\pm1\), by sending a rational pair \((x,y)\) to \((\epsilon h x,\epsilon h y,z)\).

* Both prescribed bits of a **Selmer class** can be one precisely when two explicit ray ranks agree and have the parity of \(j\). The test includes both splittings at two.
* Separate proofs that **rational pairs** on this curve achieve the required integrality at two and at three always give a single pair achieving both, in any rank. For odd \(hD\) one can include a third prime, given separate success there. The resulting pair need not minimize the denominator.
* The exact dyadic condition for a local half, including a simple pole, is [checked in Lean](Dec26SRDyadic.lean). The direct [chord proof](Dec26SRChord.lean) combines actual pairs integral separately at two and three. A [PARI script](Dec26SRRays.gp) verifies the ray examples. The descent, class field theory, elliptic group arguments and passage to rational rank remain on paper.

## Combining separate rational points without rank one

In fact let \(D\) be any nonzero integer and \(h>0\) any integer. For a prime \(q\) let \(H_q\) consist of the origin and the affine points of \(G=E_D(\mathbb Q)\) whose common denominator \(b\) satisfies \(v_q(b)>v_q(h)\).

This is a subgroup. Use the [Euler isogeny](Dec26PrimeReview.md#unconditional-rank-upper-bounds-and-exact-local-images)
\[
       E_D\longrightarrow E'_D:\ Y(Y+D)=X^3,\qquad
       (x,y)\longmapsto (-xy,-x^3).
\]
A pole of depth \(k>0\) has both coordinate valuations \(-k\) by the Fermat equation. Its image has valuations \(-2k,-3k\) and formal parameter \(-X/Y\) of valuation \(k\). An integral pair has integral image. Thus \(H_q\) is the inverse image of the [formal subgroup](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf) at depth \(v_q(h)+1\) on this integral model. This also proves denominator divisibility under multiplication at every prime, including the bad primes.

If \(P\notin H_2\) and \(Q\notin H_3\), either one of the points works or \(P\in H_3,\ Q\in H_2\). In the latter case **both** \(P+Q\) and \(P-Q\) work. The same proof holds for any two primes. All these choices keep \(D,h,z,\epsilon\) fixed.

For three individually attainable tests the only possible obstruction consists of three distinct subgroups of index two whose nonzero binary quotient characters sum to zero. Indeed a cover by three proper subgroups is irredundant since two cannot cover. Pairwise intersections lie in the third subgroup, by adding a point belonging to that subgroup alone. Modulo the common intersection any two nonzero elements from different subgroups must sum into the third. Fixing the first element and varying the second shows by subtraction that the second subgroup has just one nonzero element. By symmetry the resulting quotient is the Klein four group. Conversely its three nonzero binary characters give a cover.

When \(D\) and \(h\) are odd, \(H_2\) is the kernel of reduction on the smooth projective Fermat model over \(\mathbb Z_2\). Its only point at infinity modulo two is the chosen origin and the entire reduction group has order three. Hence separate dyadic success gives index three, precluding that obstruction. This proves the three-prime conclusion. More generally if one has separately achieved each of a finite list of primes, choose a prime divisor \(\ell_q\) of each subgroup index. It suffices that each \(\ell\) is chosen at most \(\ell\) times. Enlarge the subgroups to kernels of characters to \(\mathbb F_\ell\). At most \(\ell\) proper hyperplanes cannot cover \(G/\ell G\), by counting and their common zero. Combine the successful classes by CRT. The indices are finite since the target local groups are compact and the formal subgroups open.

For even \(D\), \(3\nmid h,\ 2\nmid h\) in the main family, the two failures are precisely the kernels of \(e_2,e_3\) on rational points. If both bits are nonzero as functions and equal, they have the same kernel. One may then include *any* third individually attainable prime. If the bits are independent, the only extra obstruction is index two with character \(e_2+e_3\).

### An integral chord formula for two and three

For the two-prime statement, here is an elementary proof on the actual Fermat equation. Absorb the signed scale \(\epsilon h\) into the pairs and use the new level \(D=n-z^3\), now **any** integer. If zero, use the zero pair. If one pair works already there is nothing to combine. In the other cases let \(P=(a,b)/p\) and \(Q=(c,e)/q\) in lowest terms with \(p\) even and prime to three, \(q\) odd and divisible by three. Thus \(2\nmid a,\ 3\nmid c\). Define integers
\[
 M=a^2-ab+b^2,\quad L=(c^2-ce+e^2)/3,\quad W=q^3/3.
\]
Indeed \(c+e\equiv0\bmod3\), so \(L=3((c+e)/3)^2-ce\) is a unit modulo three. Use coefficients
\[
 \begin{aligned}
 U&=a(c-e)WM+p^3e^2L-pq^2ML,\\
 V&=a^2WM+(b-a)p^3eL-p^2qML .
 \end{aligned}
\]
Multiplying them by \(D\) gives the two usual mixed cubic terms multiplied by \(ML\), using \((a+b)M=Dp^3\) and \((c+e)L=DW\). Expansion gives
\[
       (aU-cV)^3+(bU-eV)^3=D(pU-qV)^3.
\]
The denominator \(pU-qV\) is odd since \(V\equiv a^2WM\equiv1\bmod2\). It is a unit modulo three since \(U\equiv p^3e^2L\not\equiv0\bmod3\). The [Lean theorem](Dec26SRChord.lean) **ThreeCubesResearch.StrictReview.combine** proves existence with both reduced denominators prime to six, without a cubefree or rank restriction. This argument gives no control of the other prime factors of \(pU-qV\).

## An exact local test at two

For \(8\nmid D\) and \(x^3+y^3=D\), put \(x=X/b,\ y=Y/b\) in lowest terms with \(b>0\). The point has a half over \(\mathbb Q_2\) if and only if
\[
  4\mid b\quad\text{or}\quad
  (4\mid D,\ 2\mid b)\quad\text{or}\quad
  (2\nmid D,\ 4\mid X\text{ or }4\mid Y).
\]
Here the last clause requires odd \(D\) in either alternative. In particular for odd \(D\) the nonzero dyadic bit means either a pole of depth one, or an integral pair with even numerator of valuation exactly one. For \(v_2(D)=1\), a pole of depth one has nonzero full Kummer class and zero reduction bit.

For necessity normalize the preimage to primitive projective coordinates \(A,B,d\) over \(\mathbb Z_2\). The two tangent equations are
\[
 Xd(A^3-B^3)=bA(A^3+2B^3),\qquad
 Yd(A^3-B^3)=-bB(2A^3+B^3).
\]
If \(d\) is even, \(A,B\) are odd and the first equation forces \(4\mid b\). If \(d,D\) are odd the even coordinate on the right forces the corresponding numerator to be divisible by four. For \(d\) odd and \(D\) even both \(A,B\) are odd, forcing \(2\mid b\). If \(v_2(D)=1\) their cubes agree modulo four, forcing \(4\mid b\).

For sufficiency use [the reciprocal lift](Dec26Image63Half.lean) for \(4\mid b\). If \(D=4m,\ b=2k\), the reciprocal equation reduces to \(Xu(1-2mu^3)=k(8mu^3-1)\), with unit derivative modulo two. For \(D\) odd and \(X=4k\) use \(a=2u\) and solve
\[
             k(D-16u^3)+bu(D-4u^3)=0.
\]
Again the derivative is a unit and there is a root modulo two. The other coordinate at the tangency is \(-y(2a^3-D)/(D+a^3)\). Exchange \(x,y\) to handle \(4\mid Y\). Negation swaps coordinates so the tangent intersection and the double have the same divisibility by two. The theorem **dyadic_tangent_iff** verifies the equivalence using the explicit tangent equations.

## Measuring the two bits by finite ray groups

Write \(r\) for the ordinary 2-class rank, \(t=\operatorname{rk}_2\mathrm{Cl}_{\mathfrak m}(K)\) for \(\mathfrak m=\prod_{v\mid3}v\), and
\[
 s=
 \begin{cases}
 \operatorname{rk}_2\mathrm{Cl}_{\mathfrak l^2}(K), & v_2(D)=0,2,\quad\mathfrak l\mid2,\\
 \operatorname{rk}_2\big(\mathrm{Cl}_{(4)}(K)/\langle[(3+\eta)]\rangle\big),&v_2(D)=1.
 \end{cases}
\]
The norm of \(3+\eta\) is \(27+4D\), odd. In the notation \(V,A,B\) of [the reciprocity calculation](Dec26StrictThree.md#virtual-units-and-a-reciprocity-law),
\[
       s=r+1-\dim A(V),\qquad t=r+1-\dim B(V),
       \qquad r\le s\le t\le r+1.
\]

For \(s\) in the totally ramified case use the [dyadic order argument](Dec26StrictThree.md#a-ray-test-specifically-for-the-strict-group-at-three). If \(D=2u\) with \(u\) odd, write \(\eta/2\mapsto(c_0,c_0\omega^2)\) at the dyadic factors with \(c_0^3=u\). This choice makes the second 2-division root \(3c_0^2\omega\). Characters of the ray group modulo four are precisely the quadratic characters in \(V\), including the trivial one. Indeed a unit squareclass at each dyadic factor has discriminant dividing four via the order generated by its square root. Conversely an odd-valuation squareclass at either unramified dyadic field gives discriminant exponent three by the Eisenstein polynomial after taking valuation one. Away from two the conductor bound requires even valuations and real splitting. Use the [conductor–discriminant formula](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=174).

The residue of \(3+\eta\) modulo four is \((1,1+2\omega)\). Its ray class pairs with these characters via local reciprocity, so the only relevant Hilbert symbol is in the quadratic field \(L=\mathbb Q_2(\omega)\) against \(a=1+2\omega\). It is trivial on the unramified line and on \(-a=1+2\omega^2\). It is nontrivial on \(a\), since
\[
       (a,a)_L=(a,-1)_L=(N a,-1)_{\mathbb Q_2}=(3,-1)_{\mathbb Q_2}=-1.
\]
The last equality follows by reducing a putative sum of two squares modulo four after clearing powers of two. Its kernel on unit classes is exactly the digits \(0,\omega^2\), proving the formula for \(s\) also in this case.

For \(t\), apply the ordinary ray sequence modulo squares. A residue class represented by an element \(a\) prime to \(\mathfrak m\) maps to a square in the ray group just when there exists \(\alpha\equiv a\bmod\mathfrak m\) with \((\alpha)\) the square of a fractional ideal. Indeed this is the definition of equality modulo a ray principal ideal. Every virtual unit can be represented prime to the modulus by approximation and multiplication by a square. The signs contribute the diagonal in \((\mathbb F_3^\times)^2\). A positive representative has square norm, so its residue at the split prime equals one, leaving exactly the bit \(B\) at the ramified prime. Thus the kernel on residues has dimension \(1+\dim B(V)\), which proves the formula. This computation allows nonprincipal 2-torsion ideals.

Using the conic implication \(\ker A\subseteq\ker B\), identity (1) of StrictThree and the 2-parity theorem there gives the following table. Put \(j=\#\{p\mid D:p\equiv2\bmod3\}\), counting distinct primes. The columns give the image of \((e_2,e_3)\) on the **2-Selmer group**.

| Ray ranks | \(s\equiv j\bmod2\) | \(s\not\equiv j\bmod2\) |
|---|---|---|
| \(s=t=r\) | \(\langle(1,1)\rangle\) | zero |
| \(s=r,\ t=r+1\) | \(\langle(0,1)\rangle\) | zero |
| \(s=t=r+1\) | \(\mathbb F_2^2\) | \(\langle(1,0)\rangle\) |

Indeed the joint kernel has dimension \(r\), the kernel at three has dimension \(s\), and the whole dimension is \(d=s+\mathbf1_{s\equiv j\bmod2}\). For \(s=r\), reciprocity prescribes \(e_2=e_3\) if \(B=A\), and \(e_2=0\) otherwise. Thus the test is exactly \(s=t,\ s\equiv j\bmod2\). The table describes rational points as well whenever \(\Sha(E_D)[2]=0\). Finiteness alone suffices for that vanishing when \(d=1\), by the alternating Cassels–Tate pairing. In higher dimension finiteness alone does not give vanishing.

## Companion twists

Let \(D^\dagger\) be the positive cubefree part of \(4D^2\). It again satisfies the same hypotheses, since \(4D^\dagger\) is a rational cube times \((4D)^2\). The fields \(K\) are identical, so \(r,t\) are identical. The new parameter exchanges the exponents one and two at odd prime factors. At two it exchanges zero and two while preserving one.

In the totally ramified dyadic case \(s^\dagger=s\) and \(j^\dagger\) has opposite parity. Hence exactly one of these two 2-Selmer groups has nonzero image at three, and exactly one has a class with both bits one if \(s=t\). If \(s<t\) neither has such a class.

For \(v_2(D)=1\), we have \(j^\dagger=j\). Let \(C\) be the image of \(V\) in \(\mathbb F_4\) under the dyadic digit. It is one-dimensional over \(\mathbb F_2\), since the kernel is exactly the everywhere-unramified characters of dimension \(r\). The companion interchanges \(\omega,\omega^2\) in the orientation used for the digit, because the root \(\eta\) is replaced by a rational multiple of \(\eta^2\). Therefore the full possibilities are
\[
\begin{array}{c|ccc}
 C & s & s^\dagger & t\\\hline
 \langle\omega^2\rangle & r+1&r&r+1\\
 \langle\omega\rangle & r&r+1&r+1\\
 \langle1\rangle & r&r&r
\end{array}
\]
For the first two rows use \(t\ge \max(s,s^\dagger)\). For the last row, choose a virtual unit of digit 1. Its second component is \(-1\bmod4\) and the first is \(1\bmod4\) after normalization by squares and the norm relation. The [ternary conic](Dec26StrictThree.md#virtual-units-and-a-reciprocity-law) is then anisotropic at two. In the split and quadratic factors use coordinates \(T,X+Y\omega\), normalized with a coordinate one. Modulo four the two output components would have to be
\[
     (T^2,-(X+Y\omega)^2)=(a+b,a+b\omega^2).
\]
Eliminating \(a,b\) gives \(T^2+(X-2Y)^2=3Y^2\), impossible modulo four since all three coordinates would be even. This is **split_obstruction** in [the Lean file](Dec26SRDyadic.lean). At all other places except three the conic is isotropic, so Hilbert reciprocity forces anisotropy at three. In particular \(B=1\) on that virtual unit and \(t=r\).

This companion operation generally changes the equation \(n=z^3+\epsilon h^3D\). It is a check and a relation between finite tests, and supplies no new coordinate for the original level by itself.

## Checks on the hypotheses and examples

The product pairing used for (1) restricts to a nondegenerate alternating form on the norm kernel since the odd-degree diagonal splits it and \((a,a)=(a,-1)\). In the partially split case the extra unramified line is the radical on unit classes. Hence (1) controls the reduction bit, which is weaker than full localization there. For \(D\) odd the reduction group at two has order three instead. The published [Burungale–Skinner Corollary A.2](https://arxiv.org/pdf/2210.10730#page=51) requires good supersingular reduction. It applies at two in the odd case when \(d=1\) and the dyadic image is nonzero. For even \(D\), the displayed integral short model has discriminant valuation four or eight, precluding good reduction, and the rank passage uses the [separate finiteness input](Dec26IntegerCoordinateBSD.md) or another proof of existence.

The [PARI calculation](Dec26SRRays.gp) uses certified class groups and units. In the following table the entries are \(j,r,s,t,d\) and a rational pair, written as two numerators divided by the common denominator.

| \(D\) | Invariants | Pair |
|---:|---|---|
| 7 | \(0,0,0,0,1\) | \((2,-1)\) |
| 20 | \(2,0,0,0,1\) | \((19,1)/7\) |
| 34 | \(2,0,0,1,1\) | \((631,-359)/182\) |
| 43 | \(0,0,0,0,1\) | \((7,1)/2\) |
| 70 | \(2,0,0,0,1\) | \((53,17)/13\) |
| 92 | \(2,0,1,1,1\) | \((25903,-3547)/5733\) |
| 106 | \(2,0,1,1,1\) | \((165889,-140131)/25767\) |
| 182 | \(1,0,1,1,2\) | \((103,-101)/7\) |
| 866 | \(1,1,1,1,2\) | \((13,-11)\) |
| 1330 | \(2,1,2,2,3\) | \((11,-1)\) |

The level \(n=42,\ z=-1\) gives \(D=43\). Both bits are one but a generator can have a simple dyadic pole. Indeed the displayed denominator is two and an integral pair would have sum \(1\) since the sum divides 43 and its cube is at most \(4D\). The required square of the difference is \(57\), impossible. At \(D=34\) even the full dyadic localization is nonzero on the displayed pair by the simple-pole test. Yet **all** denominators are even by \(s<t\). Odd ordinary class number and the parity of \(j\) alone do not ensure integrality at either prime, as the rows for 34 and 92 show. The rows for 866 and 1330 exhibit integral pairs with even ray class number.

On \(n=183,\ z=1,\ D=182\) the points \(P=(11,5)/2\) and \(Q=(17,1)/3\) have respective bits \((0,1)\) and \((1,0)\). Their difference gives \((103,-101)/7\). They are independent modulo two, so rank is exactly two by \(d=2\). The minimum denominator is two. Indeed the sum of an integral pair would have to be an even divisor of 182 with cube at most \(4\cdot182\), hence two. Its squared difference would have to be \(120\), impossible. Thus simultaneous integrality at two and three can be lost by minimizing. For comparison \(D=326\) has the same five invariants but the independent PARI command **ellrank** returns rank bounds zero and a 2-descent obstruction of dimension two. This last statement records a computational check.

Both signed levels and coordinates may be negated together. For \(n\equiv\pm3\bmod9\), any integral triple forces \(\epsilon h^3D\equiv\pm2\bmod9\) and \(3\nmid h\). If \(n\equiv2\bmod4\) or \(4\bmod8\) there is one even coordinate, and taking that coordinate gives \(v_2(D)=1\) or 2, with \(h\) odd. In particular the two-ray test applies directly there unless \(D=2\). For other levels the same table only concerns coordinates with residual in the specified cubefree classes. No step forces such a coordinate with the remaining denominator dividing \(h\) for every admissible \(n\).

## Reproduction

Use PARI/GP 2.15 with `gp -fq Dec26SRRays.gp`. Compile `Dec26SRDyadic.lean` and `Dec26SRChord.lean` using the project's Lean 4.33.1 and compiled `Dec26Image63TwoLocal` dependency. A separate import and axiom check returned only `propext`, `Classical.choice` and `Quot.sound` for all three theorems.

```lean
import Dec26SRChord
import Dec26SRDyadic

/-! Kernel dependency check for the strict review. -/

#print axioms ThreeCubesResearch.StrictReview.combine
#print axioms ThreeCubesResearch.StrictReview.dyadic_tangent_iff
#print axioms ThreeCubesResearch.StrictReview.split_obstruction
```

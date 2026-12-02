# The degree-five polynomial case

There are no rational polynomials of maximum degree five whose cubes sum to a nonconstant polynomial of degree one. The following proof reduces the question to two explicit, independently checkable integer polynomial certificates. It places a restriction on parametrizations of the varying target. The integer three-cubes conjecture remains open.

## Normalize the coordinate polynomials

Let the three polynomials be $x,y,Z$. Vanishing of their degree-15 coefficient and Fermat's theorem for exponent three imply that after reordering, $x,y$ have leading coefficients $A,-A$ in degree five and $\deg Z<5$. The polynomial $s=x+y$ is nonzero because $Z^3$ cannot have degree one. Since $x^2-xy+y^2$ has degree ten and leading coefficient $3A^2$, cancellation above degree one gives $10+\deg s=3\deg Z$. This forces $\deg s=2$ and $\deg Z=4$.

Put $D=(x-y)/2$, $H=-3s$. Then
$$
 x^3+y^3+Z^3=Z^3-HD^2-H^3/108.
$$
If $C$ is the leading coefficient of $Z$, then $H$ has leading coefficient $C^3/A^2$. Let $\tau$ be the center of the quadratic $H$, namely minus its linear coefficient over twice its leading coefficient. Replace the argument by $\tau+\mu t$, where $\mu=C/A$, and divide each of $x,y,Z$ by $A\mu^5$. This makes $D,Z,H$ monic of degrees five, four, two respectively and gives $H=t^2+a$. All divisors are nonzero rationals. These changes preserve the fact that the target is nonconstant of degree one, allowing its intercept to change.

Write $Z=t^4+ut^3+vt^2+wt+z$. If $u=0$, retain that expression and put $h=1/108$. If $u\ne0$, replace $H,Z,D$ by $H(ut)/u^2,Z(ut)/u^4,D(ut)/u^5$, respectively. These monic polynomials now have the same form with cubic coefficient one in $Z$. Their new expression $Z^3-HD^2-hH^3$ has degree one with $h=1/(108u^6)\ne0$. In each chart we use $a,v,w,z$ for the resulting coefficients.

## Check the two ideal memberships

Write $D=t^5+\sum_{j=0}^4 e_jt^j$. After sequentially solving for the higher $e_j$, the coefficient of $t^{7+j}$ has coefficient $-2$ on $e_j$, for $j=4,3,2,1,0$. Thus those five equations uniquely recover $D$ with no excluded branch. The coefficients of $t^6,\dots,t^2$ must also vanish. In the zero chart their primitive integer numerators are the five generators. In the nonzero chart the $t^6$ equation has coefficient $-1$ on $h$. Solving it yields an integer polynomial $S(a,v,w,z)=512h$. Substitution into the other four equations and primitive integer normalization gives four generators. The factor $S$ is nonzero at every point of this chart. The generator and parameter computations are reproduced by [centered_system.py](centered_system.py).

The compressed files [centered_zero.json.gz](centered_zero.json.gz) and [centered_nonzero.json.gz](centered_nonzero.json.gz) give two univariate integer polynomials $P_0(z)$ and $P_1(z)$ of degrees 18 and 16. They establish the literal ideal memberships
$$
 P_0(z)\in (f_{0,1},\dots,f_{0,5})_{\mathbb Q[a,v,w,z]},
 \qquad S^2P_1(z)\in (f_{1,1},\dots,f_{1,4})_{\mathbb Q[a,v,w,z]}.
$$
For each chart, the data supply integer polynomial identities, first expressing basis rows in the input generators and then evaluating the eliminant by Horner's rule modulo those rows. The last two steps of the second chart multiply the remainder by $S$ each time. The last remainder is the zero polynomial in both cases. Each identity records its positive common denominator explicitly. [check_centered_certificate.py](check_centered_certificate.py) multiplies out these identities over the integers, checking every coefficient and each denominator. It uses SymPy for the initial coefficient derivation. Verification uses 8 and 32 basis identities and 19 reduction identities in each chart.

The leading coefficient of either $P_i$ is 5 modulo 7. In residue order $0,1,\dots,6$ their respective values modulo 7 are $(6,4,4,4,4,4,4)$ and $(5,6,4,5,6,5,1)$. For a rational zero $z=b/c$ in lowest terms with $7\nmid c$, reduction gives a zero in this table. If $7\mid c$, multiplying by $c^{\deg P_i}$ and reducing modulo 7 would give $5b^{\deg P_i}=0$, contrary to coprimality. This excludes both charts.

With Python 3 and SymPy, run

```sh
python3 check_centered_certificate.py
```

An independent elimination over the rationals uses the normalization depressing the degree-five coordinate, [system.py](system.py). [check_singular.py](check_singular.py) generates its five equations and verifies the supplied degree-66 eliminant in [eliminant.json](eliminant.json), including its membership in the coefficient ideal by a Gröbner-basis calculation with Singular. The separate Lean file [DegreeFiveEliminantNonvanishing.lean](../DegreeFiveEliminantNonvanishing.lean) proves that this degree-66 polynomial has no rational zero. For the centered proof, [DegreeFiveCenteredNormalization.lean](../DegreeFiveCenteredNormalization.lean) verifies in Lean that any bounded polynomial section yields one of the two primitive coefficient systems, including the nonzero shape condition in the second chart. [DegreeFiveCenteredHorner.lean](../DegreeFiveCenteredHorner.lean) proves that the descending coefficient lists in both charts have nonzero Horner evaluations at every rational argument. Their axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. [DegreeFiveCenteredZero.lean](../DegreeFiveCenteredZero.lean) proves that the zero chart is impossible with the same three axioms. It first deduces $w=0$ by a direct ideal identity and then obtains the degree-18 eliminant in the three remaining generators. The nonzero chart also has a complete Lean proof. The kernel verifies the 32 basis-membership identities and the final two reductions of the Horner expression. The preceding Horner steps evaluate the degree-16 polynomial directly. The proof evaluates sparse multivariate products over the rationals and checks the larger integer convolutions in separate residue classes of the exponent. Each computation has a proof of soundness. The final theorem `ThreeCubesResearch.DegreeFiveCertificate.no_linear_section_deg_le_five` reports exactly `propext`, `Classical.choice`, and `Quot.sound`. [Final Lean theorem](DegreeFivePolynomialObstruction.lean) · [Sparse-product verification](../DegreeFiveSparseCertificate.lean) · [Residue-class verification](../DegreeFiveBucketCertificate.lean) · [Lean certificate generator](generate_lean_certificate.py)

With the pinned project available, run the following command from this directory. It generates the checked Lean source in a temporary directory, rebuilds its local dependencies, and checks the final axiom report. The Python checker above provides an independent arithmetic replay.

```sh
bash check_lean.sh
```

## Earlier work

Vaserstein's Proposition 3 rules out degree at most four. The computation following the proposition treats the degree-five coefficient system over the field of seven elements. The projective root obstruction above controls rational coefficients with denominators divisible by seven as well. See [Vaserstein, *Sums of cubes in polynomial rings*, 1991](https://doi.org/10.1090/S0025-5718-1991-1052104-3).

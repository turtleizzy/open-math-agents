# A wild-prime degree bound for a polynomial cover

A [finite polynomial certificate](polynomial_residue_certificate.md) for all admissible integers has to include some formulas that work at levels of 3-adic valuation one. This imposes a degree constraint even if rational coefficients are allowed.

**Theorem.** Suppose \(x,y,z\in\mathbf Q[T]\) form a nonconstant triple, \(x^3+y^3+z^3\) has degree at most one, and at one rational parameter all three values are integral at 3 and their cube sum has valuation one. Then
\[
                          \max(\deg x,\deg y,\deg z)\ge24 .
\]
For example, this applies to any one polynomial identity representing every number \(mT+r\) with \(v_3(r)=1\) by integral values at integer inputs. It also applies to nonconstant polynomial curves on a fixed such level passing through an integral point.

The degree bound is a proof on paper. The [critical-face algebra](Dec26WildFace.lean) and the [small shapes and tie arithmetic](Dec26WildSmall.lean) have separate Lean proofs. The valuation arguments, extraction of the higher coefficients and lifting of the last root remain on paper. A lower bound on polynomial degrees gives no lower bound on the size of a single solution and no counterexample to the conjecture.

## The first nonconstant reduction

Translate the parameter and, in the linear case, rescale it so that
\[
              x^3+y^3+z^3=3(c+\epsilon T),\qquad v_3(c)=0,
              \quad \epsilon\in\{0,1\}.
\]
The point in the hypothesis is now at zero. Cubes modulo nine give the same nonzero residue modulo three for all three initial values. Write \(S=x+y+z\), \(C=z\), \(U=S-C=x+y\), \(D=(x-y)/2\). We use two versions of the same identity.
\[
\begin{aligned}
 4(c+\epsilon T)&=S^3/3+C^3-S^2C+SC^2+4UD^2,\\
 3(c+\epsilon T)&=S^3+3U(D^2-(C+S)^2/4).                        \tag{1}
\end{aligned}
\]

Give \(T\) weight \(r\), so the valuation of a polynomial is the minimum of \(v_3(f_i)+ri\) over its nonzero coefficients. At a rational weight \(r=a/b\) in lowest terms use \(\pi^b=3\), set \(T=\pi^a t\), and use the coefficientwise valuation with \(v(3)=1\). After dividing out the minimum power of \(\pi\), the reduction is a polynomial over \(\mathbf F_3\). Multiplicativity follows by multiplying these reductions.

Let \(r\) be the least weight where all coordinates have nonnegative valuation. Its existence follows from the constant terms and nonconstancy. In the linear case \(r>0\). Otherwise reduction at weight zero gives \(\bar S=0\), then dividing by three in (1) gives \(\bar x\bar y\bar z=\bar c+t\). Two factors are constant, at odds with \(\bar S=0\). In the constant case rescale by a power of three to arrange \(r>0\).

Immediately below \(r\) the minimum \(m\) of the three valuations is negative. On the entire interval \(0<\rho<r\), exactly two coordinates are minimal, with opposite initial forms, and the pair is unchanged. This is the [strict inequality argument](polynomial_boundary_reduction.md) since the right side has valuation one at every such weight. In brief, three nonzero leading forms would sum to zero and force \(v_\rho(S)=m+1/3\). At a rational break of denominator \(b'\), remove the common monomial and write the coordinate forms as polynomials in \(t^{b'}\). Their product would be a cube times a monomial of exponent nonzero modulo three, impossible by [the characteristic-three polynomial lemma](TernaryNewtonFace.lean). Away from breaks a difference of \(1/3\) cannot hold on an interval of equal integer slopes and integer intercepts. The minimal pair is locally constant because the third coordinate is strictly higher.

Choose \(x,y\) to be that pair. At \(r=a/b\), write \(d=\bar D,\ e=\bar C\). Then \(d(0)=0\), \(e(0)=\kappa\ne0\), and
\[
                        \deg d > \deg e.
\]
Indeed immediately below \(r\) the largest exponent at valuation zero in each coordinate controls its slope. The top coefficients in \(x,y\) are opposite. All exponents in \(d,e\) are multiples of \(b\).

Equation (1) gives \(v_r(S)\ge1/3\), and equality holds. Otherwise the product of the three coordinate reductions is a nonzero constant, impossible. Thus \(3\mid b\). Let \(s\) be the reduction of \(S/\pi^{b/3}\). We have
\[
              e^3-ed^2+s^3=\bar c,\qquad
              3\deg s=\deg e+2\deg d,\qquad \deg s<\deg d.         \tag{2}
\]
All exponents \(i\) of \(s\) satisfy \(ai\equiv b/3\bmod b\). Furthermore \(t^{2b}\mid s^3\) by (2), since \(t^b\mid e-\kappa\), \(\kappa^3=\bar c\) and \(t^b\mid d\). In particular \(s\) has no linear term.

Set \(Y=t^b\) and write \(e=E(Y)\), \(d=B(Y)\), \(s^3=Y^jH(Y)^3\) where \(j=1\) or \(2\). Then \(B\) and \(E\) are coprime. A common irreducible divisor would divide both \(P=E^3-EB^2\) and \(P'\), whereas \(jP-YP'=j\bar c\). This also gives coprimality of \(d,e\) by substitution.

## Differentiating before reduction

Differentiate the first line of (1) with respect to \(t\) **in characteristic zero**. The derivative of \(4UD^2\) is divisible by \(D\). For a polynomial divisible by \(D\), its coefficient at the first nonvanishing power of \(\pi\) is divisible by \(d\), by multiplicativity and \(v_r(D)=0\). Of the other terms on the right, only \(S'C^2\) can contribute through valuation \(1/3\), with coefficient \(s'e^2\) at \(1/3\). The derivative on the left is \(4\epsilon\pi^a\). In the linear case \(r\le 1/3\) would therefore give
\[
                d\mid 1-\delta s'e^2
\]
with \(\delta=0\) or \(1\), impossible at \(t=0\). In the constant case we can assume \(r>1/3\) by the initial rescaling.

It follows that \(d\mid s'e^2\). Coprimality and the degree bound in (2) give \(s'=0\). Every exponent of the nonzero polynomial \(s\) is divisible by three. Combining this with the exponent congruence gives
\[
                                  9\mid b .                       \tag{3}
\]
The [Lean proof on the reduced polynomials](Dec26WildFace.lean) checks the Bézout identity, degree comparison, constant term obstruction, derivative argument and exponent arithmetic giving (3).

## Two small shapes

Assume now that all three degrees are at most 23. Since \(b\ge9\), we can write
\[
              E=\kappa+uY,\qquad B=vY+wY^2.
\]
If \(w=0\), then \(u=0\) by degree. Otherwise compare the coefficients of \(Y^2,Y^3,Y^4\) in
\[
       E^3-EB^2+Y^jH^3=\bar c .
\]
In both cases \(u^3=uv^2+2\kappa v w\). For \(j=1\), the quadratic coefficient forces \(v=0\), giving \(u=0\). For \(j=2\), the quartic coefficient forces \(\kappa w=uv\), so \(u^3=0\), contradicting \(w\ne0\). Thus for \(h=1\) or \(2\) we have
\[
             d=\lambda t^{9h},\qquad e=\kappa,\qquad
             s=\kappa t^{6h},\qquad \lambda,\kappa\in\{1,-1\}.       \tag{4}
\]

From now on write \(r=A/(9h)\) without requiring lowest terms. This is possible because \(b\mid9h\). Use \(\pi^{9h}=3\) and \(T=\pi^A t\) with this new uniformizer. The exponent of \(s\) gives \(A\equiv2\bmod3\), and \(A>3h\).

## The next coefficients

In the ring modulo \(\pi^{9h}=3\), write
\[
 C=\sum e_i\pi^i,\quad D=\sum d_i\pi^i,\quad
 S/\pi^{3h}=\sum s_i\pi^i .
\]
These are ordinary truncated power series over \(\mathbf F_3[t]\), with zeroth terms \(e,d,s\). A term of \(e_i\) or \(d_i\) of degree \(k\) requires \(Ak\equiv i\bmod 9h\), and a term of \(s_i\) requires \(Ak\equiv 3h+i\bmod 9h\). All these polynomials have degree at most 23. The first line of (1) reduces to
\[
       \bar c+\epsilon\pi^A t=
       (S/\pi^{3h})^3+C^3-S^2C+SC^2+(S-C)D^2 .                    \tag{5}
\]

At order one, (5) gives \(\kappa d_1=d e_1\). We record a detail for \(h=2\). In this case \(e_1\) has degree at most five unless zero, and order two gives \(d\mid d_2\). At order three, reducing modulo \(d\) gives
\[
                         (e_1+s_1)^3=0\pmod{t^{18}} .
\]
The two supports are disjoint by the congruences. Thus \(e_1=d_1=0\), and \(t^6\mid s_1\). Every exponent of \(s_1\) must be odd and congruent to 2 modulo 3, since \(Ak\equiv7\bmod18\). Hence \(t^{11}\mid s_1\). At order three in (5), \(\kappa d d_3\) is a sum of multiples of \(d^2\) and of \(s_1^3\), so \(t^{15}\mid d_3\). With \(d_1=e_1=0\), order two also yields \(\kappa d_2=d e_2\).

Consequently, for both \(h\) we have
\[
                          \kappa d_h=d e_h .                        \tag{6}
\]
Read the coefficient of \(\pi^{3h}t^{6h}\) in (5). The contribution from \((S-C)D^2\) vanishes. For \(h=1\) each term contains \(d\) or \(d_1\), and for \(h=2\) it contains one of \(d,d_1,d_2,d_3\). The remaining terms give
\[
                   [t^{2h}]\,(e_h+s_h)=-\kappa .                    \tag{7}
\]
Here cubing acts trivially on the scalar coefficients.

The contribution from \(s_h\) in (7) is zero. To see this, differentiate (5) and read the coefficient of \(\pi^{4h}t^{2h-1}\). The left side is constant in \(t\). Both cubes differentiate to zero and \(S^2C\) starts too late. In \((SC^2)'\) only \(\kappa^2 s_h'\) can contribute at this degree by (4) and the bound on \(s_1\) for \(h=2\). Finally \(D\) times the cofactor in \(((S-C)D^2)'\) starts at order at least \(3h\) by (5), so the cofactor does too, since \(d\ne0\). Through order \(4h\) the only \(D\)-coefficients that can multiply it are divisible by \(d\) by (6) and the vanishing of \(d_1\) for \(h=2\). We conclude that \(2h\kappa^2[t^{2h}]s_h=0\), as claimed.

Equation (7) now forces \(2hA\equiv h\bmod9h\). In particular
\[
               A\equiv5\bmod9,\qquad
               [t^{11h}]d_h=-\lambda .                           \tag{8}
\]

## The next change of weight

Lower the weight from \(r\). The monomial of \(D\) in degree \(9h\) has valuation \(-9h(r-\rho)\) at weight \(\rho\). If a higher monomial of degree \(9h+J\) has initial valuation \(k/(9h)\), its tie occurs after a drop \(k/(9hJ)\). Here \(1\le J\le23-9h\), \(k>0\), and \(k\equiv AJ\bmod9h\). By (8), a tie occurs by a drop of \(1/(18h)\), so only \(2k\le J\) need be considered. The possibilities are as follows.

| \(h\) | \((J,k)\) with \(2k<J\) | \((J,k)\) with \(2k=J\) |
|---|---|---|
| 1 | \((11,1),(13,2)\) | \((2,1),(4,2),\ldots,(14,7)\) |
| 2 | none after \(d_1=0\) | \((4,2)\) |

The \(h=2\) row uses \(A\equiv5\) or \(14\bmod18\). In either row the first tie has positive weight.

Let \(q\) be the reduced denominator at this first tie, and \(m=-l/q\) the valuation of \(D\) there. Denote its rescaled leading polynomial by \(D_*\). Substituting the possible drops into \(r=A/(9h)\) gives the following list, with \(\mu\ne0\).

| Case | \(q\) | \(l\) | \(D_*\) |
|---|---:|---:|---|
| \(h=1,\ J=11,\ k=1\) | 11 | 1 | \(t^9(\lambda+\mu t^{11})\) |
| \(h=1,\ J=13,\ k=2\) | 13 | 2 | \(t^9(\lambda+\mu t^{13})\) |
| \(h=1,\ 2k=J\) | 2 | 1 | \(t^9(\lambda-\lambda t^2+\cdots)\) |
| \(h=2,\ 2k=J\) | 4 | 2 | \(t^{18}\lambda(1-t^4)\) |

In every row \(v(U)>m\) by strict dominance, and \(v(U)\le0\) since its constant coefficient is a unit. Also \(v(C+S)>m\). The second line of (1) therefore forces
\[
                     3v(S)=1+v(U)+2m.
\]
All valuations lie in \((1/q)\mathbf Z\). In the rows with \(l=1\) this already gives \(v(U)=0\). For \(l=2\) the other possibility \(v(U)=-1/q\) makes \(q-5\) divisible by three, impossible at \(q=13,4\). Hence \(U\) is integral with nonzero reduction \(U_*\), and the normalized leading term \(S_*\) satisfies
\[
                           S_*^3+U_*D_*^2=0.                       \tag{9}
\]

In each row there is a nonzero root of \(D_*\) of multiplicity prime to three over \(\overline{\mathbf F}_3\). For the third row the parenthesis has nonzero constant and quadratic terms, so it cannot be a cube. In the other rows the nonzero roots are simple. By (9), both \(S_*\) and \(U_*\) vanish at such a root.

Pass to an unramified extension containing its residue field and adjoin a \(q\)-th root of 3. The value group stays \((1/q)\mathbf Z\). Lift the root to a unit in this field. When \(l=2\), choose the lift to be an actual zero of the normalized \(D\) by Hensel's lemma, possible by simplicity. When \(l=1\), any lift already raises the valuation of \(D\) to at least zero. At the resulting parameter \(T\) we have \(v(T)>0\), \(v(D)\ge0\), \(v(U)>0\), \(v(S)>0\) and \(v(C)>0\). In (1) this forces \(3v(S)=1\). Every \(q\) in the table is prime to three, a contradiction.

This proves the theorem. The first unexamined degree in the tie calculation for \(h=1\) is 24. For \(h=1,\ J=15,\ k=3\) a new tie is possible at a weight with denominator divisible by three, where the last contradiction no longer applies.

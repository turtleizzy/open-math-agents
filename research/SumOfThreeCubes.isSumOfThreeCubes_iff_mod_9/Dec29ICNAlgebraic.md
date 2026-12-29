# Explicit algebraic local data at exponent \(1.406929\ldots\)

Use the setup of [the all-moduli construction](Dec29Seven.md). For any
nonzero signed integer \(n\) passing the mod-nine test one can specify
algebraic local points of degree at most eleven, rational away from
the denominator primes, for which a compatible row at every modulus
satisfies
\[
        \|T(q)\|\ll_\epsilon q^{(17-\sqrt{33})/8+\epsilon}
                  \quad(\epsilon>0).
\]
For the same local points every compatible row satisfies
\[
       \limsup_{q\to\infty}\frac{\log(1+\|T(q)\|)}{\log q}\ge7/5 .
\]
For the lower bound take a nonintegral center even when the level has
an integral solution. The explicit upper exponent here is slightly larger
than the almost-sure upper exponent \(7/5\). The constants from the
Subspace Theorem are ineffective. The local points, and the rule to
select the row by minimizing the norm, are explicit.

## A lattice bound with a divisibility condition

Let \(S\) be a finite set of primes and for each \(p\in S\) take
\(t_p,s_p\in\mathbb Z_p\) algebraic over \(\mathbb Q\), with
\(1,t_p,s_p\) linearly independent over \(\mathbb Q\).
Let \(B\ge1\) be supported on \(S\), \(G\ge1\) prime to \(S\), with
\(G\le B^{1/4}\). Suppose \(V=(x,y,z)\) is a nonzero integer triple and
\[
     G\mid x,y,\qquad
     y-t_p x,\ z-s_p x\in B\mathbb Z_p\quad(p\in S).
\]
Put \(H=\|V\|_\infty\) and \(\theta=(\sqrt{33}-1)/8\). Then
\[
                 H\gg_\epsilon (BG)^{\theta-\epsilon} .            \tag{1}
\]
The only deep input will be the \(p\)-adic Subspace Theorem of
Schlickewei, also used in [the local review](Dec26Global63Review.md).
We use its standard form with \(N\) independent algebraic linear forms at
each of a fixed finite set of places including infinity. For every
\(\delta>0\), integer vectors \(w\ne0\) whose product of these absolute
values is \(<\|w\|_\infty^{-\delta}\) lie in finitely many proper rational
linear subspaces. Including nonprimitive integer vectors is harmless,
by dividing by the common factor and using the product formula.
The usual \(p\)-adic Roth estimate follows by taking two variables.

We prove that for \(0<\epsilon<\theta\), only bounded \(B\) can have
\(H<(BG)^{\theta-\epsilon}\). Since \(\theta<3/5\), we may assume
\(H\le B^{3/4}\), and \((x,y)\ne(0,0)\) since otherwise \(B\mid z\).
Consider the integral vector of monomials
\[
                x^{m-j}y^j z^{d-m}/G^k,\qquad
                    k\le m\le d,\quad 0\le j\le m.
\]
Use \(1\le k<d\). At infinity take coordinate forms. At each \(p\)
substitute \(y-t_p x,z-s_p x\) for \(y,z\) in the same list. This is
an invertible linear transformation on the list since the substitutions
preserve the lower bound on \(m\) and their inverses do too.
The local order in each coordinate is at least
\((j+d-m)v_p(B)\). See [the finite divisibility](Dec29ICNAlgebraicPower.lean).
For the dimension \(N\) and total weight \(W\) we have
\[
    2N=(d-k+1)(d+k+2),\qquad
    6(dN-W)=(d-k+1)(d^2+dk+k^2+2d+k).
\]
The [counting identities](Dec29ICNAlgebraicCount.lean) give, as
\(d\to\infty,\ k/d\to\theta\),
\[
        W/(dN)\longrightarrow
        1-\frac{1+\theta+\theta^2}{3(1+\theta)}=\theta .
\]
Fix \(d,k\) with \(k/d,W/(dN)>\theta-\epsilon/2\). The product for
the Subspace Theorem is at most
\[
          (H^d/G^k)^N B^{-W} < (BG)^{-\epsilon dN/2}.
\]
Since the lifted vector is nonzero with height at most \((BG)^d\),
we get only finitely many proper subspaces. Each gives a nonzero
homogeneous polynomial vanishing at \(V\), by distinctness of the
monomials. It remains to exclude points on finitely many fixed curves.

## Exceptional curves

In fact on any fixed projective plane curve only bounded \(B\) is
possible under the local congruences and \(H\le B^{3/4}\), without
the condition on \(G\). First divide by the common factor \(c\)
of the triple and replace \(B\) by \(B/(B,c)\). The new height is at
most the new modulus to the same exponent and the new modulus is at
least \(B^{1/4}\). Hence we can assume primitivity.

Any fixed rational projective point gives only bounded \(B\), since
for each \(p\) it differs from \(P_p=(1,t_p,s_p)\).
We can work on an absolutely irreducible curve \(F=0\) of degree \(b\)
defined over \(\mathbb Q\). A component not defined over \(\mathbb Q\)
has rational points only on its intersection with a distinct conjugate,
a finite set. For \(p\) with \(P_p\) off the curve, \(v_p(B)\) is bounded.
Indeed, if \(p\mid B\), primitivity makes \(x\) a unit and
\(0=F(V)\equiv x^b F(P_p)\bmod p^{v_p(B)}\) after clearing denominators.
Discard those primes at a bounded cost. A line is now excluded by the
assumed independence.

For \(P_p\) on the curve with \(b\ge2\), its multiplicity \(e_p\)
is at most \(b/2\). It has a distinct conjugate of the same multiplicity,
and the line through them is not a component, so the assertion follows
by restriction to the line.

Choose a large integer \(M\) and use a rational basis of the degree-\(M\)
coordinate ring of the curve, represented by integral polynomials.
Its dimension \(N_M\) is
\[
          \binom{M+2}{2}-\binom{M-b+2}{2}=bM+O_b(1).
\]
At each remaining \(p\), choose an algebraic basis adapted to vanishing
at \(P_p\). More precisely, its elements numbered \(j=0,\ldots,N_M-1\)
can be made to vanish in the local ring to order at least
\(\lfloor j/e_p\rfloor\), where order \(l\) means membership in the
\(l\)-th power of the maximal ideal. To see this, dehomogenize at \(x=1\),
translate \(P_p\) to the origin and call the local polynomial \(f\) with
lowest degree \(e_p\). In two variables, polynomials modulo terms of
degree at least \(l\) and modulo \(f\) form a space of dimension at most
\(e_p l\). Before imposing \(f\) the dimension is \(l(l+1)/2\).
When \(l>e_p\), multiplication by \(f\) on polynomials of degree
less than \(l-e_p\) is injective after truncation, by lowest degrees.
This removes \((l-e_p)(l-e_p+1)/2\) dimensions. The bound follows,
so we can choose the basis in reverse order by linear algebra over the
algebraic field of definition.

On our primitive points, basis element \(j\) has \(p\)-adic size
\(\ll p^{-v_p(B)\lfloor j/e_p\rfloor}\), by the two local congruences
and the exact equation \(F=0\). The implied constant allows fixed
denominators. If \(v_p(B)=0\) boundedness is enough. By
[the floor sum bound](Dec29ICNAlgebraicCount.lean),
\[
   \frac{1}{MN_M}\sum_{j=0}^{N_M-1}\lfloor j/e_p\rfloor
          \ge\frac{N_M-1}{2Me_p}-\frac1M .
\]
The right side tends to \(b/(2e_p)\ge1\). Fix \(M\) large enough
that it exceeds \(4/5\) for every remaining \(p\). The product of
linear forms is then \(\ll H^{MN_M} B^{-(4/5)MN_M}\), including
the effect of discarded primes in the constant. The lifted vector has
height \(O(H^M)\), and is nonzero since some coordinate power does not
vanish. A second application of the Subspace Theorem gives finitely
many proper subspaces for large \(B\). Their equations give polynomials
nonzero on the curve by construction of the coordinate ring basis.
Thus all the points are on a finite set of projective intersections.
This proves (1).

## Choosing the local points

Use the center and notation of [the chart](Dec29Seven.md), with
\(A=(X,Y,Z)\), \(F(A)=nD^3\), \(|D|>1\), \((D,6nXYZ)=1\).
At \(p\nmid D\) take \(U_p=A/D\). At \(p\mid D\) set
\[
     m_p=\begin{cases}7&p\ne7,\\11&p=7,\end{cases}
     \qquad \sigma_p^{m_p}=1+p c_p,\qquad
     \sigma_p\in1+p\mathbb Z_p ,
\]
where \(c_p\) is the smallest positive integer such that
\(1+p c_p\equiv2\bmod4\). Hensel lifting gives the indicated unique
root, of degree \(m_p>6\) by Eisenstein at 2. Use this parameter
in the chord \(U_p=R(\sigma_p)/E(\sigma_p)\) of that chart.
It is integral and represents \(n\). Write
\[
  t_p=\frac{[u,R]}{[e,R]},\qquad s_p=\frac{R_3^2}{[e,R]} .
\]
The notation \(R_3\) denotes the last coordinate as in the chart.
The denominator is a unit and the three numerators
\([e,R],[u,R],R_3^2\) have degrees at most six. A rational linear
relation at \(\sigma_p\) would therefore give a polynomial identity.
Take its coefficients integral and primitive. The
[three chart reductions](Dec29SevenChart.lean) modulo \(p\), evaluated
at \(0,1,-1\), force all three coefficients divisible by \(p\).
Indeed at zero only the third term can survive, and then the difference
at \(1,-1\) eliminates the first term. The nonzero factors needed are
units by the center conditions. This
[triangular calculation](Dec29ICNAlgebraicChart.lean) proves the
required independence.

## The row

Write \(q=BG\), where \(B\) is supported on the denominator primes
and \((G,D)=1\). As in [the construction](Dec29Seven.md), the
gradient lattice consists of the integral vectors congruent modulo
\(q\) to multiples of a primitive local gradient direction.
For \(G\le B^{1/4}\), in the fixed chart matrix its vectors satisfy
the conditions of (1) exactly. The chart matrix is invertible over
\(\mathbb Q\). Thus the minimum is
\(\gg_\epsilon q^{\theta-\epsilon}\).
By [transference](Dec29SevenTransfer.lean) and
[rounding](Dec29SevenHeight.lean) there is a representative satisfying
both the required congruence to the local points modulo \(q\) and the
cubic congruence modulo \(q^2\), with norm
\(O_\epsilon(q^{2-\theta+\epsilon})\).

For \(G>B^{1/4}\), the planar minimum for \(y\equiv t_p x\bmod B\)
at the primes of \(B\) is \(\gg_\epsilon B^{1/2-\epsilon}\).
Use the two-variable Subspace Theorem with forms \(x,y-t_px\)
locally, and the coordinate forms at infinity. For nonzero integer
pairs of height below \(B^{1/2-\epsilon}\), the product is at most
\(B^{-2\epsilon}\), so only finitely many rational lines occur.
On each such line the common multiplier is \(\gg B\) since the
\(t_p\) are irrational. The planar rounding argument of
[the construction](Dec29Seven.md) now gives norm
\(O_\epsilon(q B^{1/2+\epsilon})=O_\epsilon(q^{7/5+\epsilon})\).
Choosing a minimum-norm representative independently at each modulus
is compatible, since the specified local points are the same.

Finally, [the deterministic lower bound](Dec29ICNGraph.md) applies
by irrationality and algebraicity of \(t_p\) at any one denominator
prime. Its use of the noncube hypothesis was only to guarantee
\(F(A)(F(A)-A_1^3)(F(A)-A_2^3)\ne0\). Here this holds also at nonzero
cube levels by \((D,XYZ)=1\) and \(|D|>1\).

The three linked ICN Lean modules cover the monomial divisibility,
weight and jet counts, the algebraic exponent identity, and the chart
rank calculation. The two applications of the Subspace Theorem, the
asymptotic estimates and the algebraic local construction are on paper.

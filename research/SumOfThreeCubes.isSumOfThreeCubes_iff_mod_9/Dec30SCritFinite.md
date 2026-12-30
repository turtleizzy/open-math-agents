# Finite partial rows may change at every cutoff

This is a paper consequence of the
[exceptional-set argument](Dec30SCritSparse.md), with its same
dependencies on the affine density theorem and the tail bounds.
The final fifth-degree identity is [proved in Lean](Dec29BlockEliminate.lean).
The new combined argument has no Lean verification.

Write \(F(Z)=\sum_{i=0}^2 Z_i^3\), \(J(Z)=(Z_i^2)_i\), and use
maximum norms.

**Finite criterion.** For any signed integer \(n\), representation
as a sum of three integer cubes is equivalent to the following.
For one fixed \(C>0\) and arbitrarily large integers \(X\), there
exist a set \(S\subset\{1,\ldots,X\}\) and triples
\(Z_q\in\mathbb Z^3\), \(q\in S\), satisfying
\[
 \begin{gathered}
       X-\#S\le X^{1/250},\qquad
       \|Z_q\|\le C q^{4/3},\qquad q^2\mid F(Z_q)-n,\\
       Z_q\equiv Z_r\bmod r\qquad(r,q\in S,\ r\mid q).             \tag{1}
 \end{gathered}
\]
There are no conditions at missing moduli or across different
cutoffs. The exponent \(1/250\) is a convenient choice with strict
margins. A constant solution gives the immediate direction.

In contrast with taking limits of full finite rows, the missing
sets can grow and need not leave any particular modulus in the limit.
The method first recovers a rational point of controlled height on a
small scale within the finite range. Two larger scales within that
same range exclude each of its possible denominator primes. It
remains open to construct (1) at every admissible level.

## Coherence on the range used

Assume (1) along \(X\to\infty\), and that \(n\) has no representation.
In particular it is a noncube. We can use a system of local points
\(U_\ell\in\mathbb Z_\ell^3\) with \(F(U_\ell)=n\) such that
\[
               Z_q\equiv U\bmod q
                         \qquad(q\in S,\ q\le X^{0.98}).           \tag{2}
\]
Here \(U\) means the collection of their residues at the prime
powers dividing \(q\).

For each prime power \(b=\ell^e\le X^{0.98}\), choose one multiple
\(r_b=b j_b\in S\) with \(1\le j_b\le X^{0.005}\), possible by
the missing count for large \(X\). For \(b\mid q\in S\),
\(q\le X^{0.98}\), the lcm of \(q,r_b\) is at most \(X^{0.985}\).
For two powers \(b,b'\) of the same prime the lcm of \(r_b,r_{b'}\)
is at most \(X^{0.99}\). In each comparison the lcm has more
than \(X^{1/250}\) multiples up to \(X\), so one belongs to \(S\).
Use (1) at that multiple. This gives coherence modulo the smaller
prime power in the second comparison, and agreement modulo \(b\)
in the first.

For the maximal such power \(b=\ell^e\) we can lift \(Z_{r_b}\)
to a local point without changing its residue modulo \(b\).
Indeed \(F(Z_{r_b})-n\) is divisible by \(\ell^{2e}\).
At primes outside \(3n\) some partial derivative is a unit.
At the remaining finitely many primes, for large \(X\) we have
\(2e>v_\ell(n)\) and
\(e>v_\ell(3)+2\lfloor v_\ell(n)/3\rfloor\). Hence a derivative
has valuation \(t<e\) since some coordinate has valuation at most
\(\lfloor v_\ell(n)/3\rfloor\). At precision \(m\ge2e\) add
a multiple of \(\ell^{m-t}\) to that coordinate to gain one digit.
The quadratic remainder vanishes modulo \(\ell^{m+1}\) and the
derivative retains its valuation. This gives (2). At primes beyond
the range, take any local point, available by the same argument
at a later successful cutoff containing the prime. All subsequent
constructions may depend on \(X\).

Choose minimizing representatives \(T(q)\) for these local points
as in [the sparse criterion](Dec30SCritSparse.md). We may now use
that row at all moduli, with the bound \(Cq^{4/3}\) on \(S\)
through \(X^{0.98}\).

## Uniformity of the observation step

We use the [local assertion (5)–(6)](Dec30SCritSparse.md#a-local-consequence-of-the-affine-argument)
also for changing rows and bases containing primes dividing \(3n\).
Here are the details of these two extensions.

With \(r_\ell=\min_i v_\ell(U_{\ell,i}^2)\) take the primitive line
\(P_\ell=J(U_\ell)/\ell^{r_\ell}\) at **every** prime. The integer
\(d_*=\prod_\ell\ell^{r_\ell}\) is bounded in terms of \(n\), since
\(r_\ell\le2\lfloor v_\ell(n)/3\rfloor\). Any observation on
these primitive lines gives an observation on the original
gradients after multiplying by \(d_*\). This costs a fixed factor
in the lower bound on the first minimum used in the contradiction.

For \(q>0\), write \(\Lambda(q)\) for \(q^{-2/3}\) times the
lattice on these primitive lines. The actual normalized difference
lattice \(q^{-4/3}(\mathcal C(q)-\mathcal C(q))\) contains
\(\Lambda(q)^*\) with index dividing \(3d_*\).
Indeed at \(\ell^e\Vert q\) the condition on a difference \(q w\)
is \(3 J(U_\ell)\cdot w\equiv0\bmod\ell^e\), relaxing the primitive
condition by at most \(r_\ell+v_\ell(3)\) digits. Thus the actual
minimum is at least \(1/(3d_*)\) times the primitive dual minimum,
and the count of affine labels uses at most \(3d_*\) translates
in the [truncated moment estimate](Dec30SCritTail.md#iteration-and-use-in-power-windows).
Both fixed factors are absorbed in the proof of the local assertion.
Use the fair bits for all primes in the homogeneous estimate.
The affine density proof allows the bad primes in the starting
modulus and needs asymptotic invariance only outside \(3n\).

Finally, in that [affine proof](Dec29FXAffineRigid.md#applying-the-result-to-the-integer-cosets)
the system of local points can vary along the subsequence, since
the equivariance used to obtain an invariant vague limit holds
separately for each system on the same space. The remaining counts
and prime estimates are uniform as well. The local assertion
therefore applies uniformly on the changing systems, with the same
fixed \(C\) and any fixed logarithmic exponent. The observations
can be taken on the actual gradients as in (6) there.

## The small scale and its rational height

Put
\[
             T=X^{1/240},\qquad Y=(\log T)^{100}.
\]
Here \(T\) without an argument is the real scale. Use the
[prime pool construction](Dec30SCritSparse.md#obtaining-the-data-on-any-sufficiently-large-pool-of-primes)
at this scale with \(\delta=0.98,\ A=100\). Indeed
\(X^{1/250}=T^{0.96}\), and \(0.98-1/100>0.96\).
All required moduli through \(T L_T\) are below \(X^{0.98}\).
The local assertion therefore produces the families of observations
and the finite recovery step gives a rational point \(P=A/D\)
of level \(n\). Write it reduced with \(D>0\).

At this single cutoff, at most \(Y^{0.98}\) primes of
\(\mathcal P=\{\ell:\ell\nmid3n\}\) up to \(Y\) can divide \(D\)
or fail \(U_\ell\equiv P\bmod\ell\). Otherwise use them as a new
pool and compare the recovery on its observations and on the union
with the initial observations, exactly as in the
[same-scale comparison](Dec30SCritSparse.md#stabilization).
We do not compare data at different cutoffs.

The point in fact satisfies the sharper height estimate
\[
                  \max(D,\|A\|)\le T^{5.4}=X^{0.0225}.             \tag{3}
\]
Every normal has size \(T^{2/3+o(1)}\) or less, and every
corresponding scalar \(v\cdot T(q)\) has size at most
\(T^{2+o(1)}\). Use the three cases of the
[finite recovery proof](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data).

* In rank three Cramer's rule bounds the height by
  \(T^{10/3+o(1)}\).
* In rank two the line has the form \((U+tV)/D_0\) with
  \(\|U\|\le T^{8/3+o(1)}\) and
  \(\|V\|,|D_0|\le T^{4/3+o(1)}\), by the two-by-two minors.
  The coefficient of \(t^i\) in
  \(f(t)=F(U+tV)-nD_0^3\) has size at most \(T^{8-4i/3+o(1)}\).
  If \(a/b\) is the repeated root in lowest terms, then
  \((bt-a)^2\) divides \(f\) over the integers by primitivity.
  Thus \(b^2\) divides the leading coefficient, of degree at
  least two, and for \(a\ne0\) the square \(a^2\) divides the
  first nonzero coefficient. Hence
  \(b\le T^{8/3+o(1)},\ |a|\le T^{4+o(1)}\), including the root
  zero separately. The presentation
  \((bU+aV)/(bD_0)\) has height at most \(T^{16/3+o(1)}\).
* In rank one \(P_i^2=n v_i/a\) with \(a\ne0\).
  Each reduced coordinate denominator squared divides \(|a|\),
  hence \(D^2\mid |a|\). Also
  \(|A_i|^2=D^2|n v_i/a|\le |n v_i|\).

These exponents give (3) for large \(X\).

## Tangency in both directions

If \(D=1\) there is a representation, contrary to assumption.
Fix any pole prime \(p\mid D\). Let \(B\) be the smallest power
of \(p\) at least \(X^{0.21}\), so \(B\le X^{0.2325}\).
Take squarefree \(G\) supported on primes of \(\mathcal P\)
in \([Y/2,Y]\) agreeing with \(P\) modulo the prime and prime
to \(D\). There are \(\gg Y/\log Y\) available primes by the
bound on omissions. Take products of
\(\lfloor0.74\log X/\log Y\rfloor\) distinct such primes.
They satisfy
\[
                X^{0.74-o(1)}\le G\le X^{0.74}.
\]
The binomial count as in the prime pool argument gives at least
\(X^{0.74(1-1/100)-o(1)}\) different products. Since
\(BG\le X^{0.9725}\), one has \(BG\in S\) for some such \(G\).

Take \(Z=T(BG)\). The congruence \(G\mid DZ-A\) and expansion
at \(A\) give \(G^2\mid 3J(A)\cdot(DZ-A)\). The absolute value of
the latter is
\[
             \ll X^{3(0.0225)+(4/3)(0.9725)}=o(G^2).
\]
Consequently we have the first exact tangent equation
\[
                        J(A)\cdot(A-DZ)=0.                        \tag{4}
\]

For the other direction put \(Q\) equal to the smallest power
of \(p\) at least \(X^{0.9}\). Thus \(Q\le X^{0.9225}\).
Among integers \(g\in[X^{0.02},2X^{0.02}]\), some \(g\) satisfies
\[
                         Qgm\in S\qquad(1\le m\le L_X).
\]
Indeed at most \(L_X X^{1/250}\) choices can fail and all the tested
moduli are below \(X^{0.98}\). Apply the uniform local assertion
at scale \(X\) with base \(Qg\) and logarithmic exponent \(100\).
It supplies a nonzero \(v\) at a modulus \(q=Qgm\) and
\(a=v\cdot T(q)\) such that
\[
 \begin{gathered}
       \|v\|\le X^{(2/3)(0.9425)+o(1)},\quad
       v\equiv c J(U_p)\bmod Q,\\
             a\equiv v\cdot U_\ell\bmod\ell\qquad(\ell\le Y).
 \end{gathered}
\]
The last congruences use (7) of the sparse argument and
\(Y\le(\log X)^{100}\). At all the primes available for \(G\)
above, they imply \(Da\equiv v\cdot A\bmod\ell\).
The product of these primes exceeds every fixed power of \(X\),
while both sides are of polynomial size. Hence \(Da=v\cdot A\)
over the integers.

Reducing this equality modulo \(Q\) yields
\[
                    Q\mid c J(U_p)\cdot(A-DU_p).
\]
The common power of \(p\) in \(c,Q\) divides every coordinate of
\(v\) and is therefore at most \(\|v\|\). Since
\[
          0.9-(2/3)(0.9425)>0.2325 ,
\]
the remaining power is divisible by \(B\). As
\(Z\equiv U_p\bmod B\), we get the reverse contact
\[
                      B\mid J(Z)\cdot(A-DZ).                     \tag{5}
\]

Choose \(i\) with \(p\nmid A_i\). By (4), (5),
\(F(A)=nD^3\) and \(B\mid F(Z)-n\), the
[fifth-power identity](Dec29BlockEliminate.lean) gives
\[
           B\mid F(A)(F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3)
                             (A_i-DZ_i)^5 ,
\]
with cyclic subscripts. The last factor is a unit at \(p\).
The product of the first three factors is nonzero since \(n\)
is a noncube, and by (3) its absolute value is
\(O(X^{9(0.0225)})=o(B)\). This is the contradiction, proving
the finite criterion.

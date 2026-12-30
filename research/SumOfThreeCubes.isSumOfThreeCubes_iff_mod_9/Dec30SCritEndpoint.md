# Which rows attain the exceptional-set endpoint?

This paper argument continues [the sparse criterion](Dec30SCritSparse.md)
and [the inverse sum calculation](Dec30SCritDensity.md). It uses the
same notation and inherits the affine paper input of the former.

Assume \(n\) has no representation as a sum of three integer cubes,
and fix a row. There is an exact characterization of
\[
                      E_C(X)=O(X^{1/3})                            \tag{1}
\]
for some \(C>0\). Namely, the following three properties together
are necessary and sufficient.

1. There is a rational point \(P=A/D\) of level \(n\), written in
   reduced form with positive denominator \(D=p^d,\ d>0\), and
   \(U_\ell=P\) at every prime \(\ell\ne p\).
2. \(J(A)\cdot U_p=nD^2\).
3. In coordinates with \(p\nmid A_0\), put
   \[
       R_i=A_0^2 U_{p,i}^2-A_i^2 U_{p,0}^2\quad(i=1,2).
   \]
   Order the last two coordinates so that
   \(v_p(R_1)\le v_p(R_2)\), and put \(\beta=R_2/R_1\).
   The planar slopes satisfy
   \[
    \rho(B)=\min\{\max(|x|,|y|):(x,y)\in\mathbb Z^2\setminus\{0\},
                    \ y\equiv\beta x\bmod B\}\gg\sqrt B
                               \qquad(B=p^e,\ e\ge1).            \tag{2}
   \]
   Here \(R_1\ne0\) follows from the first two properties.

These properties in fact give \(E_C(X)\asymp_C X^{1/3}\) for
every \(C>0\), with constants allowed to depend on the row.
For sufficiency and this last estimate, a noncube \(n\) suffices,
regardless of representation by other triples.

## The number of active primes

First assume only \(E_C(X)\ll X^\alpha\) for some \(0\le\alpha<1\),
and keep the nonrepresentation assumption. The
[sparse criterion](Dec30SCritSparse.md) gives \(P=A/D\) with
\(D>1\), tangent agreement at every prime, and a set of exceptional
primes with convergent reciprocal sum outside which
\(U_\ell\equiv P\bmod\ell\). Call a prime active if \(U_\ell\ne P\)
in \(\mathbb Q_\ell^3\). Every pole is active. We claim that if
there are at least \(k\) active primes, then
\[
                    E_C(X)\gg X^{1/3}(\log X)^{k-1}               \tag{3}
\]
for all large \(X\), with constants allowed to depend on the
chosen \(k\) primes.

Take a set \(S\) of \(k\) such primes, including one pole \(p\).
Use the squarefree multipliers \(\mathcal G\) from the last section
of the sparse criterion, additionally omitting \(S\), the prime
divisors of \(\gcd_i A_i^2\), and \(3\). This still has positive
density. Write \(W\) for \(J(A)\) divided by its content, and
choose an integral unimodular matrix \(U\) taking \(W\) to the
last coordinate vector. For \(\ell\in S\) define columns
\[
             c_\ell=U J(U_\ell),\qquad
             a_\ell=(U^{-1})^{\mathsf T}(D U_\ell-A).
\]
The last coordinate of \(a_\ell\) vanishes by tangency. Also
\(c_\ell\cdot a_\ell\ne0\), since otherwise the line through
\(P,U_\ell\) would lie on the cubic, as in
[the single-pole proof](Dec30SCritDensity.md#the-center-and-the-pole).
In particular the first two entries of \(c_\ell\) cannot both be
zero.

Denote the minimum valuation of these first two entries by
\(r_\ell\). By a common integral shear adding a multiple of the
second row of \(U\) to the first, arrange that the first entry has
this valuation at every \(\ell\in S\). After dividing out the
common power, each prime forbids at most one residue for the
shear coefficient, so use CRT. Use \(c_\ell,a_\ell\) for the
resulting columns and set
\[
  K=\prod_{\ell\in S}\ell^{r_\ell},\qquad
         c_\ell=(K u_\ell,K u_\ell\beta_\ell,u_\ell s_\ell)
\]
where \(u_\ell\) is a local unit and \(\beta_\ell,s_\ell\) are
integral locally.

Let \(B=p^e b\) have support \(S\), with \(p\nmid b\) and
\(b\le B^{1/100}\), and set \(N=\sqrt B\). Choose integers
\(x,y\), nonzero as a pair, of size at most \(N\), with
\(y\equiv \beta_\ell x\bmod \ell^{v_\ell(B)}\) throughout \(S\),
by the same square pigeonhole argument as at a single prime.
In particular \(x\ne0\). Choose a residue \(z\bmod B\) reducing to
\(s_\ell x\) at these prime powers. Define a residue \(\gamma\bmod B^2\)
by the local expressions
\[
                3K(x a_{\ell,1}+y a_{\ell,2})
                         \pmod{\ell^{2v_\ell(B)}},
\]
using indices \(1,2,3\) in the transformed coordinates. At \(p\)
we have
\[
         v_p(\gamma)\le\log_p N+O(1)\le 0.51e+O(1),                \tag{4}
\]
since \(a_{p,1}+\beta_p a_{p,2}\ne0\) and \(y\equiv\beta_p x\bmod p^e\).

For \(G\in\mathcal G\) and a positive integer \(d_1\), choose the
least absolute residue \(j\equiv d_1Gz\bmod B\) and put
\[
            V=U^{-1}(d_1 G K x,d_1 G K y,j)^{\mathsf T}.
\]
It is proportional to the local gradients modulo \(B\) and to
\(W\) modulo \(G\). Taylor expansion as in
[the two real phases](Dec30SCritDensity.md#the-two-real-phases)
gives for any admissible \(Z\) at \(BG\)
\[
       3 V\cdot(DZ-A)/G^2\in\mathbb Z,\qquad
       3 V\cdot(DZ-A)/G^2\equiv d_1\gamma\overline G\bmod B^2 .
\]
Thus \(M(BG)\le C(BG)^{4/3}\) implies
\[
 \left\|\frac{d_1\gamma\overline G}{B^2}\right\|_{\mathbb R/\mathbb Z}
 \ll\left(\|d_1Gz/B\|_{\mathbb R/\mathbb Z}+d_1G/N\right)(N/G)^{2/3}.
                                                                    \tag{5}
\]
The implied constant is uniform in \(B,G,d_1\).

The inverse sum from the single-pole proof remains \(o(N)\)
on fixed positive-length subintervals of \((0,N]\), for every
fixed \(d_1>0\) and arbitrary linear twist, uniformly as \(B\)
grows in this range. To verify this, split the phase by CRT into
the inverse term of modulus \(p^m\), \(e\le m\le2e\) by (4) after
cancellation, and a term of period dividing \(b^2\) on the units.
In the proof of [inverse sum (2)](Dec30SCritDensity.md#an-elementary-inverse-sum)
include \(b^2\) in the step of the progressions, in addition to
any fixed periodic restrictions. This multiplier is prime to
\(p\), so the leading denominator after the fifth-degree expansion
is unchanged. The progression lengths are still
\(\gg N/(b^2p^{2e/5})\gg B^{0.08}\), while the leading denominator
is at most \(p^{e/30}\). Hence the same four differencings give
cancellation. Fixed periodic restrictions suffice by truncating the
squarefree and omitted-prime conditions, using
[(10) of the sparse criterion](Dec30SCritSparse.md#from-prime-agreement-to-the-lower-bound).

Now the two alternatives for \(z/B\) in the single-pole proof
show that \(\gg N\) distinct \(G\in\mathcal G\), \(G\le N\), fail
the indicated height bound. The constant is uniform for these
\(B\), since an exceptional sequence with fraction tending to zero
would give the same contradiction after passing to a subsequence.

For each \(\ell\in S\setminus\{p\}\) choose its exponent in \(b\)
independently from one through
\(\lfloor\log X/(1000 k\log\ell)\rfloor\). Choose \(e\) largest
with \(p^e b\le X^{2/3}\). These choices give
\(\gg(\log X)^{k-1}\) different \(B\asymp X^{2/3}\) in the required
range. The moduli \(BG\le X\) for different \(B\)'s are disjoint,
since \(G\) is prime to \(S\). This proves (3). In particular (1)
forces just one active prime. It is the only prime of the denominator,
which proves the first two properties.

## The planar minimum is necessary

We can now work in the original coordinates with
\(W=J(A)\) as in [the single-pole proof](Dec30SCritDensity.md).
The nonvanishing of \(J(U_p)\cdot(DU_p-A)\) shows that \(R_1,R_2\)
cannot both vanish. At \(B=p^e\) choose a minimizing pair
\(x,y\) of size \(H=\rho(B)\le\sqrt B\). Suppose along a sequence
\(H/\sqrt B\to0\). Put
\[
                         N_1=B^2/H^3\ge\sqrt B.
\]
Use exactly the vector and phase congruence of (6) in that proof
with \(d=1\). Its vertical coefficient always has size at most
\(B/2\), and the other coefficients are \(O(GH)\). For fixed
small \(c>0\) and \(c N_1\le G\le2c N_1\), critical height implies
\[
 \left\|\frac{\alpha\overline G}{B^2}\right\|_{\mathbb R/\mathbb Z}
        \ll\frac{B+GH}{(BG)^{2/3}}
        \ll c^{-2/3}\frac{H^2}{B}+c^{1/3},
\]
where \(\alpha\) is the phase numerator of that proof.
Choose \(c\) small and then \(B\) large so this is below \(1/6\).
The inverse sum still gives \(o(N_1)\), because the progression
lengths have only increased, and its valuation bound still holds.
Taking \(G\) prime to \(3p\) already suffices here. The cosine
argument therefore gives \(\gg N_1\) failures below \(2c B N_1\).
But
\[
                     N_1/(B N_1)^{1/3}=B/H^2\longrightarrow\infty ,
\]
contrary to (1). This proves (2).

## Sufficiency

Assume the three listed properties at a noncube. At \(q=BG\),
\(B=p^{v_p(q)}\), first take an integral representative of all
the local points modulo \(q^2\) on the plane
\(J(A)\cdot Z=nD^2\). As in [the planar rounding argument](Dec29Seven.md#applying-the-estimate),
the content of the normal divides \(nD^2\) by local solvability,
and one can correct an initial CRT representative by \(q^2\)
times a multiple of a Bézout vector.

Let \(e_i\) be the three coordinate vectors, and set
\(E_i=A_0^2 e_i-A_i^2 e_0\) for \(i=1,2\).
The lattice \(a+\beta b\equiv0\bmod B\) in the two integers
\(a,b\) has index \(B\) and minimum \(\gg\sqrt B\) by (2).
Thus it supplies two independent pairs of size \(O(\sqrt B)\).
For each, the direction \(aE_1+bE_2\) is perpendicular to
\(J(A)\) and its pairing with \(J(U_p)\) is divisible by \(B\).
Adjusting by \(q\) times either direction preserves both required
congruences. Rounding with these two directions on the plane gives
\(M(q)\ll q\sqrt B\). Summing the resulting exceptional count
\(O_C(\min(\sqrt B,X/B))\) over \(B\) gives (1) for every \(C>0\).
The matching lower bound is exactly
[SCritDensity](Dec30SCritDensity.md).

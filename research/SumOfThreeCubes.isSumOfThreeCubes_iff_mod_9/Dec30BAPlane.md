# A restriction on a single marked prime

This is a paper argument without Lean verification. It applies to
homogeneous line lattices with a congruence condition on short vectors.
It includes an elementary two-dimensional version of a
Furstenberg-type argument for commuting multiplications.

Let \(S\) be any set of primes avoiding \(\ell\) and \(P_v\) a
primitive local direction in \(\mathbb Z_v^3\) at each \(v\in S\).
Here vectors of the lattice are written as **columns** and the mark
\(u\) is a nonzero row in \(\mathbb Z_\ell^3\). For \(q\) supported
on \(S\) put
\[
 L(q)=\{w\in\mathbb Z^3:
  w\in\mathbb Z_vP_v+v^{\operatorname{ord}_v q}\mathbb Z_v^3
                                          \text{ for }v\mid q\}.
\]
Assume that for every \(e\ge1\) there is \(\delta_e>0\) such that
\[
 w\in L(q),\quad \|w\|<\delta_e q^{2/3}
           \quad\Longrightarrow\quad u w\in\ell^e\mathbb Z_\ell.
                                                               \tag{1}
\]

**Theorem.** Suppose a rational plane \(V\) contains either

* one \(P_v\) that is on no rational ray, or
* directions at two primes given by distinct rational rays.

Then \(u\) annihilates \(V\), and at most two of the \(P_v\) are
outside \(V\). For the second conclusion it suffices that (1) hold
on the primes in the given hypothesis together with any three
specified primes outside the plane, in which case we derive a
contradiction.

To see the relevance of (1), suppose there are integral columns
\(T(q)\) of size \(O(q^{4/3})\) for every positive modulus, with
\(T(q)\equiv u^{\mathsf T}\bmod \ell^{\operatorname{ord}_\ell q}\)
and, for every \(v\in S,\ h=\operatorname{ord}_v q\),
\[
        T(q)\equiv0\bmod v^h,\qquad P_v^{\mathsf T}T(q)\equiv0\bmod v^{2h}.
\]
For an \(S\)-supported \(b\), \(w\in L(b)\), the integer
\(w^{\mathsf T}T(b\ell^e)\) is divisible by \(b^2\). For sufficiently
small \(\delta_e\) in (1) this integer is strictly smaller than
\(b^2\) in absolute value, hence zero. The \(\ell\)-congruence gives
(1). This applies to a difference of critical systems agreeing
locally at the primes of \(S\), and to a limit with a single nonzero
local column as in [the cubic argument](Dec30BACubic.md) under a
bound at all moduli.

## Multiplications on a solenoid

Use the [approximation lemma](Dec30BAStarScale.md) with notation
\(X,\chi\) as there. Its formula (1) will be denoted (2) here.

## Proof of the marked restriction

First, (1) forces \(u\) to annihilate every rational ray among the
\(P_v\), by testing a fixed primitive integral vector at all powers
of \(v\). If \(P_v\) is irrational in a rational plane \(V\), at
arbitrarily large \(h\) the lattice \(V\cap L(v^h)\) has a basis
of lengths \(O(v^{h/2})\), by the consecutive-minima argument in
[the fixed-prime test](Dec30BACubic.md#a-fixed-prime-test).
The basis determinant in the fixed plane lattice is \(\pm v^h\),
a unit at \(\ell\). Applying (1) at each fixed \(e\) to both basis
vectors proves that \(u\) annihilates \(V\) as claimed.

Make a unimodular integral change so \(V\) is the horizontal plane.
It suffices to adjust the constants in (1) by a fixed factor.
Write the last component of \(u\) as \(u_3\ne0\), the first two
being zero. Suppose three directions outside the plane occur at
\(t,p,r\). For \(v\) among these three, scale its representative by
a local unit so it is
\[
              P_v=(a_v,v^{e_v}),\qquad
 N_v=\mathbb Z_v a_v+v^{e_v}\mathbb Z_v^2,\qquad
 D=\prod_{v=t,p,r}v^{e_v}.
\]
Here \(a_v\) is a two-dimensional column, primitive when \(e_v>0\),
and \(N_v\) has local index \(v^{e_v}\).

Let \(G_i\to\infty\) run through moduli supported on the primes
in the hypothesis inside \(V\). On the horizontal integral lattice
impose their rank-two line conditions at \(G_i\), and also impose
membership in \(N_v\) at the three transverse primes. This gives
lattices of index \(A_i=G_i D\). We can arrange a basis matrix
\(C_i\) for each, with columns of length \(O(\sqrt{A_i})\).
Indeed, for one irrational direction in \(V\), start with the fixed
lattice of index \(D\) and use arbitrarily large depths with bounded
normalized basis lengths, by the same consecutive-minima argument.
For two distinct rational directions take comparable large powers
of the two primes. Every nonzero vector has nonzero determinant
with at least one of the two fixed integral primitive generators,
and that determinant is divisible by the corresponding prime power.
Thus its length is \(\gg\sqrt{A_i}\), and planar basis reduction
again gives the bound.

For a modulus \(q=A_i b\) with \(b\) supported on \(t,p,r\), seek
a vector
\[
                     w=(C_i z,A_i k),\qquad z\in\mathbb Z^2 .
\]
It already satisfies the horizontal-prime conditions. At a
transverse prime \(v\), let \(h=\operatorname{ord}_v b\).
The necessary and sufficient condition at depth \(e_v+h\) is
\[
 C_i z\in k A_i v^{-e_v}a_v+v^h N_v,\quad\text{or equivalently}\quad
 z\equiv k d_{i,v}\pmod{v^h},\qquad
 d_{i,v}= C_i^{-1}(A_i v^{-e_v}a_v)\in\mathbb Z_v^2.           \tag{3}
\]
Indeed the vertical coordinate fixes the multiplier modulo \(v^h\)
to \(kA_i v^{-e_v}\). The horizontal lattice at \(v\) has basis
\(C_i\) and equals \(N_v\).

Choose \(B_i\asymp\sqrt{A_i}\) supported on \(t,p,r\) with all
three exponents tending to infinity, for instance by rounding each
prime power down from \(A_i^{1/6}\). Take \(D_i\in\mathbb Z^2\)
representing all \(d_{i,v}\) modulo the respective powers in \(B_i\).
Pass to a subsequence with
\[
 \xi_i=\left(D_i/B_i,\ (D_i-d_{i,t})/B_i\right)
                         \longrightarrow \xi\qquad\text{in }X^2.
\]
Use (2), with its fixed \(k>0\). For each fixed \(g=p^a r^b t^c\)
from that lemma, now put \(b_i=B_i/g\), integral for large \(i\).
The centered representative \(z\) for (3) at modulus \(b_i\)
satisfies
\[
                    \|z\|/b_i=\|\chi(k g\xi_i)\|_{\mathbb T^2}.
\]
In fact if \(c\ge0\), \(b_i\mid B_i\), and \(kD_i\) works. If
\(c<0\), replace \(D_i\) by \(D_i+B_i z_0\), where
\(z_0\equiv(d_{i,t}-D_i)/B_i\bmod t^{-c}\). This supplies the
extra \(t\)-adic digits. The extra summand \(k g z_0\) modulo one
is exactly the negative \(t\)-adic fractional part in the character.

For \(q_i=A_i b_i\) the normalized horizontal and vertical lengths
are therefore bounded by
\[
 \frac{\|C_i z\|}{q_i^{2/3}}\ll g^{-1/3}\|\chi(k g\xi_i)\|_{\mathbb T^2},
 \qquad \frac{A_i k}{q_i^{2/3}}\ll k g^{2/3} .
\]
For fixed \(g\) take \(i\) large and then let \(g\to0\) along (2).
Both bounds tend to zero in this order. But
\(\operatorname{ord}_\ell(u w)=\operatorname{ord}_\ell(u_3 k)\)
is finite and fixed, since \(\ell\nmid A_i\). Taking \(e\) one
larger contradicts (1) and proves the theorem.

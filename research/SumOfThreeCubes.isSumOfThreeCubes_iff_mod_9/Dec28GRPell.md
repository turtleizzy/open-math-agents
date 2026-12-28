# Exact Pell traces at two infinite families of hard levels

The [quartic construction](Dec27CRPellReturn.md) puts
$$
 3A=v(4u^3+v^3),\qquad 3Y=u(u^3-2v^3),\qquad
 9Q=2u^6+10u^3v^3-v^6.
$$
It gives $A^3+4Y^3=3Q^2$. Its local analysis leaves $3\nmid m$
and $4\nmid m$ as possibilities for representing $3m$. A global
Pell point must satisfy
$$
              (mQ)^2+Ad^2=4,\qquad 2\mid mA+d .
$$

[Dec28GRPell.lean](Dec28GRPell.lean) proves that such exact points exist
for two unbounded sequences of positive $m$, respectively $1$ and
$82$ modulo $108$. In particular $3m$ is always $3$ modulo $9$.
The triples are
$$
          ((mA+d)/2,\ mY,\ (mA-d)/2).
$$
Changing signs gives the other hard residue class.

## Two directions and initial points

| $u$ | $v$ | $A$ | $Y$ | $Q$ | $m_0\bmod108$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| $-7$ | $4$ | $-1744$ | $1099$ | $1298$ | $1$ |
| $-4$ | $1$ | $-85$ | $88$ | $839$ | $82$ |

Here is a short recipe for the initial constants. For the first row take
$$
 (m_0Q+d_0\sqrt{1744})/2=
 ((316141343972498+7570212227550\sqrt{1744})/2)^5.
$$
For the second row take
$$
 (m_0Q+d_0\sqrt{85})/2=((83+9\sqrt{85})/2)^{210}.
$$
These recipes explain how the constants were found. Lean starts from
the explicit integers, checking their norm, size, even $d_0$, residue
of $m_0$, and $m_0Q\equiv2\bmod108$ by kernel computation.

## Tripling

Write $T_k=m_kQ$ and use
$$
 m_{k+1}=m_k(T_k^2-3),\qquad d_{k+1}=d_k(T_k^2-1).
$$
This cubes the unit and preserves the norm. The identities
$$
 T_{k+1}-2=(T_k-2)(T_k+1)^2,\qquad (T_k^2-3)-1=(T_k-2)(T_k+2)
$$
give
$$
 108\cdot9^k\mid T_k-2,\qquad
 3^k\mid d_k,\qquad 2\mid d_k,\qquad m_k\equiv m_0\bmod108.
$$
Thus $2\mid m_k A+d_k$ by the cubic identity modulo two.
Each multiplier $T_k^2-3$ exceeds one and is coprime to $m_k$ since
$3\nmid m_k$. Every earlier multiplier divides $m_k$, so the
multipliers are pairwise coprime.

The Lean theorems GRPell.odd_levels and GRPell.even_levels include the
norm, congruences, $m_k>k+2$ and the three-cubes statement for every
$k$. GRPell.disjoint proves the coprimality assertion. The axiom
checks report only propext, Classical.choice and Quot.sound.

The direction is fixed along either sequence. Prescribing an arbitrary
$m$ remains open in this construction.

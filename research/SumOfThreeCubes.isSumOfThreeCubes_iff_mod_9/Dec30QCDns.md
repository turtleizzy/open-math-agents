# Everywhere locally soluble planes in every real slope interval

For a nonzero signed integer \(n\not\equiv4,5\bmod9\), choose any
positive modulus \(M\) coprime to \(630n\), a unit \(k\bmod M\),
and a nonempty open interval in \(\mathbb R\). There are reduced
slopes \(i/j\) in that interval, with arbitrarily large \(j>1\),
such that \(i\equiv k,\ j\equiv1\bmod M\), and the following holds.

Choose \(d\) with \(j\mid id+3\). Use [the full lattice](Dec30QCSpl.md)
\[
 \begin{aligned}
 m&=ds+jt,\\
 x&=jm-2s,\quad y=(i-j)m+2s,\quad z=(j-i)m-s,\\
 F_{i,j,d}(s,t)&=x^3+y^3+z^3.
 \end{aligned}
\]

* This binary cubic is irreducible over \(\mathbb Q\) and **represents
  \(n\) over \(\mathbb Z_p\) at every prime \(p\)**. It represents
  \(n\) modulo every positive integer. The same fixed \(i,j,d\)
  work for all of these places.
* The projected lattice in \((s,x)\) has the smallest possible
  index \(j^2\) for this reduced slope. All integer points have
  [integral companions](Dec30QCSft.md) on the nodal branch
  at the shift \(x\mapsto x+3s\).
* The denominators may be chosen of the form
  \(j=(1+n^2w^3)^3\).

Real solubility follows directly from odd homogeneity and a nonzero
value, e.g. \(F(0,1)=j^6\). These are conclusions about individual
locally soluble binary cubics. The existence of an integral pair
\((s,t)\) at the prescribed level remains open. A solution on any one
of the planes would give the required three cubes.

## Construction

Take \(N=\pm n\) in one of the sign classes from
[the integral-slope construction](Dec30QCSft.md).
That construction gives \(b,K\) with \(3K=N(1+N^2b^3)\)
and \(G_K\) representing \(N\) modulo all positive integers.
Put \(D=630N^2\).

For any lower bound, choose coprime positive integers \(u,v\) with
\(u\) above the bound and
\[
 u\equiv1,\quad v\equiv b\pmod{3D},\qquad
                 N(u^3+N^2v^3)\equiv3k\pmod M .
\]
At primes of \(M\), the diagonal form \(N U^3+N^3 V^3\) takes
every unit value by [binary cubic surjectivity](BinaryCubicSurjectivity.lean)
and scalar lifting. Combine these residues by CRT.
The resulting modular pair is primitive. First lift \(v\) to a
positive integer, then avoid divisibility by the finitely many
primes of \(v\) when lifting \(u\). See
[the diagonal residue](Dec30QCDnsMod.lean),
[primitive lifting](Dec30QCDnsPrimitive.lean) and
[the simultaneous prescription](Dec30QCDnsSelect.lean).

Fix integers \(c,e\) with \(e>0\) and
\(N(c/e)^3/3\) in the prescribed interval. This is possible by
[continuity and rational density](Dec30QCDnsReal.lean).
Take \(u>|c|\) above and set
\[
 H=(eu-c)^3+N^2(ev)^3>0,\qquad R=3DMvH .
\]
For an arbitrarily large positive multiple \(B\) of \(R\), put
\[
 r=N^2e^2B^3,\quad U=u+cr,\quad W=1+er=1+N^2(eB)^3,
 \quad j=W^3,\quad 3i=N(U^3+N^2v^3).
\]
The divisibility by three follows from the prescribed class modulo
\(3D\). The same class gives \(i\equiv K\bmod D\). The inverse of
three modulo \(M\) gives \(i\equiv k\bmod M\), and \(j\equiv1\)
modulo \(DM\). Also \(U,v\) remain coprime.

Any prime common to \(U^3+N^2v^3\) and \(W\) divides \(H\), by
\(eU\equiv eu-c\bmod W\). But \(W\equiv1\bmod H\), and
\((N,W)=1\). Thus \((i,j)=1\). Finally
\[
             \frac ij\longrightarrow \frac N3\left(\frac ce\right)^3.
\]
See [assembly](Dec30QCDnsBuild.lean),
[the fixed resultant](Dec30QCDnsStep.lean) and
[the interval condition](Dec30QCDnsDense.lean).

## Local proof

At the primes dividing \(630N\), use the congruence
\[
                 F_{i,j,d}(s,t-ds)\equiv G_K(t,s)\pmod D .
\]
Thus \(F\) takes an integral value \(Na\) with
\(a\equiv1\bmod 630N\). Scalar multiplication of both parameters
lifts this to \(N\) through all powers of each such prime, including
at three since \(9\mid630\). See
[transport](Dec30QCDnsRule.lean) and
[the prime-power argument](Dec30QCDnsBad.lean).

At \(p\nmid630N\), work in \(\mathbb F_p\).

1. If \(p\mid j\), then \(id=-3\), \(1+N^2(eB)^3=0\),
   and \(F(s,0)=(-s)^3\). Take \(s=N eB\).
2. If \(p\mid i\), then \(U^3+N^2v^3=0\), and both \(U,v\)
   are units. Thus \((-Nv/U)^3=N\). Use \(F(0,t)=(j^2t)^3\).
3. Otherwise \(p\ge11\), \(i/j\ne0\), and
   \[
       F(j^2s,t-djs)=j^6 G_{i/j}(t,s).
   \]
   Apply the [Hessian calculation](Dec30QCSftHessian.lean)
   to \(N/j^6\).

These [unit witnesses](Dec30QCDnsGood.lean) again lift by scaling.
CRT gives [all finite moduli](Dec30QCDnsAll.lean) and compactness
gives [integral \(p\)-adic points](Dec30QCDnsPadic.lean).
Negating both inputs returns \(n\) if \(N=-n\).

## Irreducibility and verification

A rational projective zero would give an integral one. Fermat's
theorem at exponent three forces one of \(x,y,z\) to vanish,
with the other two opposite. These alternatives give either
\(s=t=0\), \(i=0\), or \(i=-j\). Coprimality and \(j>1\) exclude
the last two. The [irreducibility proof](Dec30QCDnsIrred.lean)
uses the theorem from Mathlib.

Lean 4.33.1 checks sixteen modules under
[Dec30QCDnsFinal](Dec30QCDnsFinal.lean), with outside project imports
Dec30QCSplSharp, Dec30QCSftFinal and Dec30QCLineCRT.
The Mathlib imports are NumberTheory.FLT.Three,
Topology.Algebra.Order.Archimedean and Topology.Order.IntermediateValue.
The axiom check for ThreeCubesResearch.QC.Dns.everywhere reports
only propext, Classical.choice and Quot.sound. This statement includes
all finite congruences, all \(p\)-adic places, irreducibility,
the integral companions, the projected determinant and the
simultaneous real interval and congruence conditions on the slope.

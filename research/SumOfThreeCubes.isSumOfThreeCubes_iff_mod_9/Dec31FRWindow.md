# A logarithmic prime band, a pole prime and one auxiliary prime

This paper argument prepares the four-round test in
[Game](Dec31FRGame.md). It uses the dynamical input of
[Cusp](Dec30SCritCusp.md) only to supply one vector with a known
charge. The later exclusion uses the elementary index argument of
[Index](Dec31FRIndex.md).

Fix \(n\ne0\) and constants
\[
    0<\beta'<\beta<1/3,\qquad \beta/2<\theta<1/3,\qquad \eta>0.
\]
Let \(A\) be sufficiently large in terms of \(n\), set
\[
 \begin{gathered}
    T=\log X,\quad Y=\lfloor AT\rfloor,\quad K=10^8\log T,\\
    M_\ell=\ell^{\lfloor 3004\log Y/\log\ell\rfloor}\quad(\ell\le Y),
    \qquad L=\prod_{\ell\le Y} M_\ell,\qquad
    Q_p=p^{\lfloor (1-\beta')T/\log p\rfloor}\quad(p\le X^\theta).
 \end{gathered}
\]
Letters \(\ell,p\) in these ranges denote primes.
Let \(\mathcal B\) be the primes in \([Y/2,Y]\) away from \(3n\).
The **auxiliary primes** are those in
\([e^{K/4},2e^{K/4}]\), thus larger than \(Y\) for large \(X\).
We have \(\log L=O_A(T)\) by the elementary upper prime bound.

At a cutoff suppose that for each \(p\le X^\theta\) there is a
local system \(U^{(p)}_\ell\in\mathbb Z_\ell^3\), for all primes
\(\ell\), of level \(F(U^{(p)}_\ell)=n\). These systems can vary
with both \(X,p\). Require agreement of the systems modulo each
\(M_\ell,\ \ell\le Y\). In system \(p\) consider the moduli
\[
 \begin{gathered}
   q=BGmh\le X,\qquad
   B=1\ \text{or a power of }p,\qquad
   G>X^\beta\ \text{squarefree on }\mathcal B\setminus\{p\},\\
   m\le e^{\sqrt T},\quad m\mid L,\quad Gm\mid L,\qquad
   h=1\ \text{or an auxiliary prime other than }p,\qquad
   p^{\nu_p(q)}\le Q_p .                                          \tag{1}
 \end{gathered}
\]
Assume the gain implication of
[Finite, (1)](Dec31FRFinite.md) holds at these moduli in the
residue classes of the indicated systems. It suffices that at
each such modulus some representative with this residue is a hit
passing the implication. Each test uses only the common data, the
data at \(p\) through \(Q_p\), and at most the single residue
at one other prime \(h\). In particular the higher local digits
chosen for different systems need not agree.

**Theorem.** If these systems exist for arbitrarily large \(X\),
then \(n\) is represented by three signed integer cubes. A
representation supplies such systems with a uniform \(\eta\)
at all sufficiently large cutoffs by taking constant data.

## A charged vector at every required product

Assume nonrepresentation. Work for the moment in any one of the
systems, possibly varying with the cutoff. Use the primitive line
lattices \(L(q)\), first lengths \(\ell_1(q)\), normalized
\(\lambda(q)=q^{-2/3}\ell_1(q)\), and minimum representatives
\(Z'_q\) of [Cross](Dec30SCritCross.md). By
[Coherence](Dec31FRCoherence.md#the-test-and-the-rational-center),
the implication assumed here gives
\[
     \lambda(q)\le\eta/|n|\ \Longrightarrow\
          \ell_1(q)\|Z'_q\|_\infty/q^2\le(10^8|n|)^{-1}.            \tag{2}
\]

Fix \(b=BG\) in (1) with \(\log b/T\) bounded away from one.
For all sufficiently large cutoffs there is some \(q=bd\)
in (1) with \(\log d=o(T)\), and a shortest nonzero \(v\in L(q)\),
such that
\[
 \begin{gathered}
      z=v\cdot Z'_q,\qquad
      z\equiv v\cdot U^{(p)}_\ell\bmod\ell
                                \quad(\ell\le Y),\\
     \|v\|\le X^{o(1)}\ell_1(b),\qquad
      \|v\|\le b^{2/3}X^{o(1)},\qquad |z|\le X^3.                 \tag{3}
 \end{gathered}
\]

Here are the details of the sampling adjustment to
[Cusp](Dec30SCritCusp.md#obtaining-charges-uniformly-on-a-multiplicative-interval).
First find \(b'=b u\) with \(\lambda(b')\le e^{-K/1000}\)
by using just these possible factors for \(u\).

* Include the product \(\prod_{\ell\mid3n}\ell^{1+2\nu_\ell(3n)}\)
  and independent uniform exponents from zero through
  \(\lfloor(\log T)^{1/4}\rfloor\) at the primes up to that
  latter bound, as in [Digits](Dec30SCritDigits.md).
* Include independent fair bits at all primes away from \(3n\)
  through \(2K^{1+1/40}\).
* Optionally append one uniform auxiliary prime other than \(p\).

All prime powers in \(u\) outside the auxiliary prime are bounded by
\(Y\) eventually. For the uniform exponents this uses
\((\log T)^{1/4}\log\log T=o(\log T)\), and the fair bits use
primes of size \((\log T)^{O(1)}\). Even with the extra prime the
log cost is \(O_n(K^{1+1/40}\log K)=o(\sqrt T)\). The \(p\)-power
restriction in (1) holds since \(t=\log B/T\le1-\beta-\delta\)
for some fixed \(\delta>0\) and \(G>X^\beta\). Thus the sampled
moduli are tested.

If no such \(b'\) exists, the largest logarithmic gap of the two
normalized lattices is \(<K/10\) at all samples, before and after
the extra prime, by [Tail, (1)](Dec30SCritTail.md). Use the
homogeneous and affine bounds of
[WeakTail](Dec30SCritWeakTail.md#large-initial-thresholds-at-sublinear-cost).
In that proof the choice \(K=T^{1-\delta}\) enters only to bound
the log cost and to make \(Te^{-K/4}\le e^{-K/8}\) eventually.
Both bounds hold here. The exclusion of one prime from the last
dyadic band changes its count by at most one. The parent label has
log discrepancy \(O_n(T)\) as there, since the moduli have
logarithm \(O(T)\), and they still tend to infinity uniformly
by \(b>X^\beta\). The recursions in WeakTail apply unchanged,
with the bit exponent \(1/40\), giving tight linear shapes and
an affine lower tail tending to zero.

Consequently the argument of
[Haar](Dec30SCritHaar.md) and Cusp gives affine Haar as the
subsequential limit, using the uniform exponents for invariance
under each fixed prime multiplication and a constant index after
passing to a subsequence. The fixed index divides \(3|n|\).
The open region of Cusp, with the threshold in (2), is impossible
under (2) and has positive Haar measure. This contradiction proves
the existence of \(b'\).

Use only multipliers \(j\le Y^{3000}\) all of whose prime factors
are \(\le Y\). For \(b'j\) we remain in (1), since \(G\) is
squarefree, the individual small prime powers in \(u\) are
\(\le Y\), and \(Y^{3002}\) is smaller than each \(M_\ell\).
The bound \(\lambda(b'j)\le j^{1/3}\lambda(b')\) gives (2) on
all these moduli. Also \(e^{-K/1000}<Y^{-10000}\) eventually.
The transport lemma of Cross needs only the indicated smooth
multipliers. To check this, restrict its possible isolated sites
in (5) to these multipliers. From an isolated site the comparison
uses only powers of two times integers \(\le Y\). Its rectangular
grids use \(h2^i3^j\) with \(h\le Y\). In the last case restrict
the indices \(t\le Y^6\) of (9) there to smooth indices. The
linear functional proof uses the same reference and the same
two-by-two minors on this smaller family. All indices \(B,Bh\)
in the final residue argument there remain, since this \(B\) is
a power of a prime at most \(Y\). Thus Cross supplies (3).
The length bounds follow by inclusion and the determinant at \(b\).
The charge bound uses the elementary \(O(q^2)\) bound for a
minimizer by reduction modulo \(q^2\).

## A center common to the charges

First use just the system \(p=2\), \(B=1\) and squarefree \(G\)
on \(\mathcal B\) with \(\log G/T=2/3+o(1)\). For example take all
products of \(\lfloor(2/3)T/\log Y\rfloor\) primes there.
For large fixed \(A\) the band is sufficiently large by the
elementary dyadic prime estimate. At least \(1/3-o(1)\) of the
primes of each product have \(v\ne0\bmod\ell\) in (3), since
the other primes have product at most \(\|v\|\).
On these primes the gradient lies in the span of \(v\bmod\ell\).
The union of the indicated primes has relative size at least
\(1/3-o(1)\) in the whole band, by taking expectations over
uniform products.

Apply [finite rational recovery](Dec30SCritSparse.md#recovering-one-rational-point-from-bounded-data)
to the pairs (3) and this union of primes. Its required product
is \(>X^{c_0}\) for a fixed \(c_0=c_0(n)\). We obtain
\(P=a/D\) of level \(n\) and height at most \(X^{c_0}\), with
a common set of agreeing primes \(\mathcal P\) in the band,
discarding a product at most \(X^{c_0}\) from the union.
This works with \(Y=\lfloor AT\rfloor\). Indeed the log size of
the union is at least \(cAT\) for an absolute \(c>0\) and all
large \(X\). Take \(A\) so large that
\[
              cA-c_0>\max(c_0+10,C_1),
\]
where \(C_1\) is the pool size constant in
[Index](Dec31FRIndex.md#the-length-calculation) for \(C=c_0\).
The height exponent \(c_0\) depends only on \(n\), and \(C_1\)
can be chosen independently of \(A\) as explained there.

For **every** system and **every** charge in (3) we now have
\(Dz=v\cdot a\). The difference is divisible by the product
of \(\mathcal P\) by the common residues, and is too small
to be nonzero. Thus for \(G\) on \(\mathcal P\) the vector \(v\)
belongs to the lattice \(L'(BG)\) of
[Index, (1)](Dec31FRIndex.md), using the \(p\)-system when
\(B=p^e\) at a pole. Indeed \(v\cdot P=z\) is integral and
Taylor expansion at the residue \(U^{(p)}_p\) modulo \(B\)
gives \(3n v\cdot(Z'_q-U^{(p)}_p)\in B^2\mathbb Z_p\) as in
[Contact](Dec31FRContact.md#obtaining-a-shortest-direction-with-a-known-charge).
For \(B=1\) there is no pole congruence to check.

## Excluding the poles

Now apply Index, choosing the products \(G\) there for any
\(s>\beta,\ t+s<1\) with fixed margins, and using (3).
All such products have \(\log G/T=s+o(1)\). Nonrepresentation
gives \(D>1\). The base-one argument of Index and
[Pole](Dec31FRPole.md) gives \(p\le X^\theta\) for every
\(p\mid D\), including the immediate case \(D=X^{o(1)}\).
Choose any one such pole. All powers of this prime in the
two-scale argument are tested in the **same** \(p\)-system,
and its agreement on \(\mathcal P\) was already established.
The contradiction of Pole, using the conclusions of Index,
therefore applies. This proves the theorem.

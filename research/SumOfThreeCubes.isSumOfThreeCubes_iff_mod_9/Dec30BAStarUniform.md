# Two uniform restrictions for a marked family of lattices

These paper estimates are used in [the iteration](Dec30BAStar.md).
The only dynamical input is the
[three-prime approximation lemma](Dec30BAStarScale.md), proved separately
by a compactness argument. None of these arguments has Lean verification.

## Data and quantifiers

Fix a finite set \(S\) of primes, a prime \(\ell\notin S\), positive
real numbers \(\delta_e\) for every integer \(e\ge1\), and \(\eta>0\).
The following data may vary.

* Each \(P_p\), \(p\in S\), is a primitive column over \(\mathbb Z_p\)
  in dimension three.
* The mark \(u\) is a primitive row over \(\mathbb Z_\ell\).
* Lengths are given by any Euclidean metric of covolume one on
  \(\mathbb Z^3\). Thus \(|w|=\|g w\|_2\) on columns and the dual
  length on rows is \(|c|=\|c g^{-1}\|_2\) with
  \(g\in\mathrm{SL}_3(\mathbb R)\).
* For every positive integer \(A\) supported on \(S\), set
  \[
    L(A)=\{w\in\mathbb Z^3:
     w\in\mathbb Z_p P_p+p^{\operatorname{ord}_p A}\mathbb Z_p^3
                                  \text{ for every }p\mid A\}.
  \]

The hypothesis on the data, for all such \(A\) and all \(e\ge1\), is
\[
 w\in L(A),\quad |w|<\delta_e A^{2/3}
            \quad\Longrightarrow\quad u w\in\ell^e\mathbb Z_\ell .
                                                               \tag{1}
\]
All moduli below are positive integers supported on \(S\). A
rank-two Euclidean lattice of covolume \(d\) is called **thin** if
its first minimum is less than \(\eta\sqrt d\). Otherwise it has
a basis of lengths \(O_\eta(\sqrt d)\). Indeed take a shortest
vector of length \(x\), extend to a basis and reduce the second
vector along the first. Its perpendicular length is \(d/x\) and
its other component has length at most \(x/2\). Since the second
length is at least \(x\), this gives \(x^2\le 2d/\sqrt3\), and the
lower bound on \(x\) controls the second length.

There is **one constant \(K\ge2\)** depending only on
\(S,\ell,(\delta_e)_{e\ge1},\eta\), valid for both assertions
below, for every choice of the varying data satisfying (1).
The covolume of \(L(A)\) is \(A^2\) by the local indices.

## Plane estimate

Let \(c\) be a primitive nonzero integral row with \(C=|c|\). Assume
\[
 cP_p\in p^{\operatorname{ord}_p A}\mathbb Z_p\quad(p\in S),
 \qquad A/C^3\ge K ,
\]
and that for at least three distinct \(p\in S\) the valuation of
\(cP_p\) is exactly \(\operatorname{ord}_p A\). Depth zero is allowed.
Then
\[
              H=L(A)\cap\ker c\quad\text{is thin, of covolume }AC.
                                                               \tag{2}
\]

Indeed \(c(L(A))=A\mathbb Z\), by the congruences and the inclusion
\(A\mathbb Z^3\subset L(A)\). Consecutive layers have distance \(A/C\),
giving the covolume in (2). Suppose there are counterexamples with
\(A/C^3\to\infty\). All notation in this proof may depend on the
sequence index. By finiteness of \(S\), fix the same three primes
\(t,p,r\) with exact valuations along a subsequence.

Take a basis matrix \(D\) with two integral columns for \(H\),
with \(\|g D\|\ll_\eta\sqrt{AC}\). Its columns have lengths
\(o(A^{2/3})\). By (1), for every fixed \(e\) eventually
\[
             u\equiv \gamma c\pmod{\ell^e}
                  \quad\text{for some }\gamma\in\mathbb Z_\ell^\times .
                                                               \tag{3}
\]
In fact \(H\) has index \(A\) in \(\ker c\cap\mathbb Z^3\), whose
covolume is \(C\) by primitivity. Thus \(D\) spans the whole kernel
at \(\ell\). The mark vanishes on this kernel modulo \(\ell^e\),
and primitivity of \(u,c\) makes the proportionality factor a unit.

Choose \(a\in\mathbb Z^3\) with \(ca=1\). Let \(a_0\) be the real
vector normal to \(\ker c\) with \(ca_0=1\), so \(|a_0|=1/C\).
Write
\[
        D\theta=A(a-a_0),\qquad \theta\in\mathbb R^2 .
\]
For \(v=t,p,r\) define the local columns \(d_v\) by
\[
         Dd_v=A\big(P_v/(cP_v)-a\big),\qquad d_v\in\mathbb Z_v^2 .
\]
These are integral because \(A/(cP_v)\) is a local unit and the
right side belongs to the local lattice \(H\otimes\mathbb Z_v\).
For an additional modulus \(b\) supported on \(t,p,r\), consider
\[
                      w=D z+k A a,\qquad z\in\mathbb Z^2 .
\]
It lies in \(L(Ab)\) precisely when
\[
            z\equiv k d_v\pmod{v^{\operatorname{ord}_v b}}
                                  \qquad(v=t,p,r).             \tag{4}
\]
To verify this, at \(v\) let \(h=\operatorname{ord}_v A\) and
\(j=\operatorname{ord}_v b\). Subtract \(kA P_v/(cP_v)\), which
belongs to every local depth and has the desired value under \(c\).
The depth-\((h+j)\) lattice intersected with the kernel is exactly
\(v^j(H\otimes\mathbb Z_v)\). Indeed, if
\(\lambda P_v+v^{h+j}x\) is in the kernel then
\(\lambda cP_v\in v^{h+j}\mathbb Z_v\), so \(v^j\mid\lambda\)
by exactness at \(h\), and the reverse inclusion is immediate.
This gives (4).

Put \(R=\sqrt{A/C^3}\). Choose \(B\asymp R\) supported on \(t,p,r\)
with all three exponents tending to infinity, by rounding each
prime power down from \(R^{1/3}\). Take an integral column \(d\)
representing all \(d_v\) modulo the respective powers in \(B\).
In the notation of the [approximation lemma](Dec30BAStarScale.md),
pass to a subsequence with
\[
          \xi_B=\left((d+\theta)/B,\ (d-d_t)/B\right)
                                 \longrightarrow \xi\in X^2 .
\]
That lemma supplies a **fixed** \(k>0\) and numbers
\(f=p^i r^j t^a\), \(i,j\ge0,\ a\in\mathbb Z\), tending to zero,
such that \(\|\chi(k f\xi)\|_{\mathbb T^2}\ll_\xi f\).
Fix such an \(f\), then take the sequence index sufficiently large.
The number \(b=B/f\) is integral. For (4) we may choose a solution
\(z\) with
\[
          \|z+k\theta\|_2/b\le\sqrt2\,\|\chi(k f\xi_B)\|_{\mathbb T^2}.
\]
If the exponent of \(t\) in \(f\) is nonnegative, use
\(z\equiv k d\bmod b\), since \(b\mid B\) and the local component
of \(k f\xi_B\) is integral. For negative exponent \(a\) choose an
integer column \(z_0\equiv(d_t-d)/B\bmod t^{-a}\), and use
\(z\equiv k(d+Bz_0)\bmod b\). This supplies the extra \(t\)-adic
digits. The summand \(k f z_0\bmod1\) is the negative \(t\)-adic
fractional part in the character. In both cases reduce \(z+k\theta\)
by multiples of \(b\) coordinatewise.

The component of \(w\) normal to \(\ker c\) has length \(kA/C\).
The other component is \(D(z+k\theta)\). Thus
\[
   \frac{|w|}{(Ab)^{2/3}}
       \ll k (R/b)^{2/3}+(b/R)^{1/3}\|\chi(k f\xi_B)\|_{\mathbb T^2}.
\]
For fixed \(f\) the upper limit over the sequence is
\(O_{\xi,k}(f^{2/3})\).
But \(cw=kA\) and (3) give
\(\operatorname{ord}_\ell(u w)=\operatorname{ord}_\ell k\)
eventually, by using \(e=1+\operatorname{ord}_\ell k\).
Choose \(f\) sufficiently small for this fixed \(\delta_e\), then
take the sequence index large. This contradicts (1), proving (2).

## Ray estimate

Let \(W\) be a primitive nonzero integral column and \(\pi\) orthogonal
projection off \(W\). Let the intersection of \(L(A)\) with the ray
space \(\mathbb Q W\) be \(\mathbb Z\,dW\) with \(d>0\). Put
\[
      S_0=d|W|,\qquad P_0=A/\sqrt{S_0},\qquad R=S_0/P_0 .
\]
Thus \(\pi L(A)\) has covolume \(P_0^2\), by completing \(dW\)
to a basis. Assume there are moduli \(D,B_*\) with
\[
 \begin{gathered}
        W\in L(D),\qquad D/|W|^{3/2}\ge K,\\
        \gcd(A,B_*)=1,\qquad W\in L(B_*),\qquad
                       K\le R\le B_*/K ,
 \end{gathered}                                                \tag{5}
\]
and at least three distinct prime-power factors
\(v^{\operatorname{ord}_v B_*}\ge K\), \(v\in S\). Then
\[
                             \pi L(A)\ \text{is thin}.         \tag{6}
\]

Suppose this fails along a sequence with all thresholds \(K\)
tending to infinity. Fix three such primes \(t,p,r\) on a subsequence.
The first line of (5) and (1) give \(uW\to0\) in \(\mathbb Z_\ell\).
Take a short basis of the nonthin projection of lengths
\(O_\eta(P_0)\), and lift both vectors to \(L(A)\). Together with
\(dW\) the lifts form a basis of determinant \(\pm A^2\), a unit at
\(\ell\). Thus for large indices one of the lifts \(V\) satisfies
\[
                   uV\in\mathbb Z_\ell^\times,\qquad
                   |\pi V|\ll_\eta P_0 .
\]
Write its real decomposition as \(V=\pi V+\theta dW\).

We can choose \(G_0\mid B_*\) with \(G_0\asymp_S R\) and
\(\operatorname{ord}_v G_0,\operatorname{ord}_v(B_*/G_0)\to\infty\)
for all \(v=t,p,r\). In fact choose \(m\to\infty\) so slowly that
\(J=(tpr)^m\) satisfies \(J^2\mid B_*\) and
\(J\le\min(R,B_*/R)\). Choose a divisor of \(B_*/J^2\) between
\(R/(J\max S)\) and \(R/J\) by multiplying one prime at a time.
Multiply this divisor by \(J\) to obtain \(G_0\).

Pass to a further subsequence with
\(\xi_0=(G_0\theta,0)\to\xi\) in \(X\). The one-coordinate case
of the [approximation lemma](Dec30BAStarScale.md), or its stated
case applied to \((\xi,0)\), gives a fixed \(k>0\) and numbers
\(f=p^i r^j t^a\to0\) as before with
\(\|\chi(k f\xi)\|_{\mathbb T}\ll_\xi f\).
For each fixed \(f\), eventually \(G=G_0 f\) is an integral divisor
of \(B_*\), so
\[
                     w=kG V+b dW\in L(AG)
\]
for every \(b\in\mathbb Z\). This follows from membership at \(A\)
and at \(G\) separately, using (5). Choose \(b\) to minimize the
axial length. As the local component of \(\xi_0\) is zero,
\[
        |w|\ll kG P_0+S_0\|\chi(k f\xi_0)\|_{\mathbb T}.
\]
Since \(S_0 P_0^2=A^2\), after division by \((AG)^{2/3}\) the two
terms are \(O(k f^{1/3})\) and
\(O(f^{-2/3}\|\chi(k f\xi_0)\|_{\mathbb T})\), respectively.
The upper limit for fixed \(f\) is \(O_{\xi,k}(f^{1/3})\).
Yet \(uW\to0\) and \(uV,G\) are units at \(\ell\), so eventually
\(\operatorname{ord}_\ell(u w)=\operatorname{ord}_\ell k\).
Again this contradicts (1).

These proofs by contradiction give the asserted uniformity.
Enlarging either threshold only strengthens its assumptions, so
one common \(K\) suffices. No rate for it is obtained.

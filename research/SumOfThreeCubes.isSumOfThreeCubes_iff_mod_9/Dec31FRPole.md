# Excluding a denominator at a single finite cutoff

This completes the argument of
[the finite-table theorem](Dec31FRFinite.md). We work along a
putative sequence of successful cutoffs with \(n\) unrepresented
and use [the contact estimates](Dec31FRContact.md).
In particular \(P=a/D\) is a rational point of polynomial
height with \(D>1\), and \(W\) is primitive on \(J(a)\).
All logarithms in exponents are divided by \(T=\log X\).

Choose any prime \(p\mid D\) at each cutoff. Pass to subsequences
on which these limits exist
\[
 \begin{aligned}
     m&=\lim \log\|W\|/T, &
     \ell&=\lim \log\|N_*\|/T,\\
     \pi&=\lim \log p/T, &
     d&=\lim \operatorname{ord}(D),
 \end{aligned}
\]
where \(N_*\) is shortest nonzero integral perpendicular to \(W\),
and \(\operatorname{ord}(x)=\nu_p(x)\log p/T\) as in Contact.
All limits exist after selection by the polynomial bounds.
The content of \(J(a)\) divides \(|n|\), so
\(\|a\|=X^{m/2+o(1)}\), and \(0\le\pi\le d\le m/2\)
using \(F(a)=nD^3\). For each additional choice of base we may
pass to a further subsequence for the inputs of Profile.

## Controlling the size of the prime

At \(B=1\) we have \(t=\xi=\upsilon=0\), \(\omega=m\)
and \(\rho=\ell\). The generic exclusion of
[Profile](Dec31FRProfile.md#excluding-the-generic-range), applied
as \(s\downarrow\beta\), gives
\[
                   m\le 2\beta/3\qquad\text{or}\qquad
                   \ell\le\beta/3 .                              \tag{1}
\]
Indeed the alternative of an inherited minimum is impossible.
If \(m>2\beta/3\), the plane term is strictly smallest for
\(s>\beta\) sufficiently close to \(\beta\), so by (3) of
Contact,
\[
                   \operatorname{ord}(a\times N_*)\ge d-o(1).
                                                                    \tag{2}
\]

We claim \(d\le\beta/2\). This is clear if \(m\le2\beta/3\)
or \(d=0\). Otherwise (2) gives
\[
                 a=uN_*+E,\qquad \operatorname{ord}(E)\ge d-o(1)
\]
with \(u\in\mathbb Z_p^\times\). Indeed \(N_*\) is primitive,
and \(a\) has a unit coordinate at the pole. Since
\(J(a)\cdot N_*=0\), one has \(J(a)\cdot E=F(a)\).
Expanding \(F(a-E)\) yields
\[
                \operatorname{ord}(F(N_*))\ge 2d-o(1).
\]
If \(F(N_*)\ne0\), this implies \(2d\le3\ell\le\beta\).

The case \(F(N_*)=0\) infinitely often is impossible. By the
classical exponent-three case of Fermat's theorem, \(N_*\) is
a permutation of \(\pm(1,-1,0)\). The corresponding coordinates
\(a_i,a_j\) satisfy \(a_i^2=a_j^2\). They cannot be opposite
since \(n\) is a noncube. They are therefore equal, and at
the pole are units with
\(\operatorname{ord}(a_i+a_j)\ge d-o(1)>0\), impossible
since \(\operatorname{ord}(2)=o(1)\).
This proves the claim, so \(p\le X^\theta\) eventually.

## Two scales at the same pole

Choose a number \(\tau\) as follows.

* If \(\pi=0\), take \(\max(\beta,2/9)<\tau<1/3\).
* If \(\pi>0\), take \(\tau=k\pi\) with \(k\) the largest
  integer such that \(k\pi<1/3\). Since
  \(\pi\le\beta/2<1/6\), \(k\ge2\) and
  \(\tau\ge k/(3(k+1))\ge2/9\).

In either case we have
\[
        2/9\le\tau<1/3,\quad 2\tau>\beta,\quad
                       \beta<\tau+\pi .                         \tag{3}
\]
Use a power \(B=p^e\) of size \(X^{\tau+o(1)}\), available
by rounding down the exponent when \(\pi=0\) and taking
\(e=k\) otherwise. Choose \(s>2\tau\) arbitrarily close
to \(2\tau\), avoiding the finitely many ties in (1) of
Contact. Then \(s>\beta,\ \tau+s<1\) and the inherited case
is impossible. Either remaining case gives
\[
                         f\ge\tau-o(1).                           \tag{4}
\]

For a second power of \(p\) take \(t\in(2/3,1-\beta)\)
if \(\pi=0\). If \(\pi>0\), let \(t\) be the greatest multiple
of \(\pi\) strictly below \(1-\beta\). In particular
\(t\ge1-\beta-\pi>2/3-\pi\). Use this base
\(p^e=X^{t+o(1)}\) with \(s<1-t\) sufficiently close to
\(1-t\), again avoiding ties. The direction \(W\) is impossible.
Indeed it would have \(\omega=t+m\), whereas
\(t+m>2/3\) by \(m\ge2\pi\), and (1) of Contact requires
\(\omega<2(t+s)/3\). The plane case gives
\(r\ge t-\rho-o(1)\) with \(\rho<(t+s)/3\).
The inherited case gives \(r\ge t-\xi-o(1)\)
with \(t-\xi>(t+s)/3\). For the indicated choice of \(s\)
both bounds imply
\[
                           r\ge\tau-o(1).                         \tag{5}
\]
For \(\pi=0\) this follows from \(\tau<1/3\).
For \(\pi>0\) both lower bounds strictly exceed
\(\tau-\pi\) by a fixed margin, and finite orders are
multiples of \(\log p/T=\pi+o(1)\). This yields (5).
The local system is fixed within each cutoff, so (4) and (5)
concern the very same \(U_p\).

## The modular line

Write \(U=U_p\). The four coefficients of
\[
              F(a x+U y)-n(Dx+y)^3
\]
have order at least \(\tau-o(1)\) by (4)–(5) and the two
level equations. We use \(z\equiv z'\) in this section for
a difference of order \(\ge\tau-o(1)\). This convention is
preserved under boundedly many additions or multiplications
by \(p\)-integral elements, and in cancellation of factors
of order \(o(1)\).

Choose \(i\) with \(a_i\) a unit. The forms
\(s=a_i x+U_i y,\ t'=Dx+y\) are a unimodular change of
variables over \(\mathbb Z_p\). For the other two indices
write \(a_b x+U_b y=x_b s+y_b t'\), \(b=j,k\).
Coefficient comparison gives
\[
        x_j^3+x_k^3\equiv-1,\qquad y_j^3+y_k^3\equiv n,\qquad
        x_j^2y_j+x_k^2y_k\equiv x_jy_j^2+x_ky_k^2\equiv0 .
\]
Take \(x_j\) a unit, interchanging the indices if necessary.
Then \(\Delta=x_jy_k-x_ky_j\) has order \(o(1)\).
Indeed a positive lower bound on its order along any subsequence
would make \(y_b\) proportional to \(x_b\) to some positive
order. The first mixed equation would force the factor to have
positive order, contradicting \(\operatorname{ord}(n)=o(1)\).
The mixed equations give
\(\Delta x_jy_j\equiv\Delta x_ky_k\equiv0\), hence
\(y_j\equiv0\), \(\operatorname{ord}(y_k)=o(1)\), \(x_k\equiv0\).
With \(\zeta=-x_j\), and \(R=a-DU\), this proves
\[
   \zeta^3\equiv1,\qquad a_j+\zeta a_i\equiv U_j+\zeta U_i\equiv0,
             \qquad R_k\equiv0,\quad a_i,R_i\in\mathbb Z_p^\times.
                                                                    \tag{6}
\]

Here are two useful consequences.

1. **\(m\ge\tau\).** The nonzero integer \(a_i^3+a_j^3\)
   is divisible to order \(\ge\tau-o(1)\). Its two factors
   \(a_i+a_j,\ a_i^2-a_ia_j+a_j^2\) have common divisor at
   \(p\) dividing 3 because \(a_i\) is a unit. One must therefore
   have order at least \(\tau-o(1)\), and the sizes are
   at most \(X^{m+o(1)}\).
2. **No short normal.** Suppose \(0\ne N\perp W\) is integral
   of norm \(\le X^{\tau-c}\) for a fixed \(c>0\), and
   \(\operatorname{ord}(R\times N)\ge\tau-o(1)\).
   Equation (6) implies \(N_k\equiv0\), hence \(N_k=0\).
   Write \(a_j/a_i=u/v\) in lowest terms. Then \(N_i v^2+
   N_j u^2=0\), so \(\max(|u|,|v|)^2\le\|N\|\).
   Again \(u^3+v^3\ne0\) has order at least \(\tau-o(1)\)
   and \(v\) is a unit. Its two factors as above are too small.

## Finishing at the first scale

As \(m\ge\tau>2\beta/3\), we have \(\ell\le\beta/3\).
First suppose \(m>\tau+\ell\). Revisit the first base
\(t=\tau\) with \(s>2\tau\) sufficiently close to \(2\tau\).
The inherited case is impossible as before. The direction \(W\)
would give \(\omega=\tau+m>2\tau\), too large. A plane
normal \(N_B\) has exponent \(\rho<(\tau+s)/3\), so
\(\rho+\ell<m\). If \(N_*\) and \(N_B\) were independent,
their cross product would be a nonzero integral multiple of
the primitive \(W\), impossible by size. Thus \(N_0=\pm N_*\)
in (2) of Contact. Its exponent is \(\ell<\tau\) and
\(\operatorname{ord}(R\times N_0)\ge\tau-o(1)\). This is
excluded by consequence 2 of (6). We conclude
\[
                  \tau\le m\le \tau+\ell,\qquad
        3m/2\le 3\tau/2+\beta/2<2\tau+\pi/2\le 2\tau+3d .         \tag{7}
\]

Finally use this same base \(t=\tau\) with \(s<2\tau\)
sufficiently close to \(2\tau\). The direction \(W\) is
excluded since \(\tau+m\ge2\tau>2(\tau+s)/3\).
The plane case would give \(\rho<(\tau+s)/3<\tau\) and
the same excluded short normal. Thus (4) of Contact holds,
and \(\xi<(2\tau-s)/3\). Choose \(s\) so close that
\[
                   2\xi<\tau,\qquad 2\tau-\xi+3d>3m/2 .           \tag{8}
\]

By (7), \(m/2<\tau\), so \(a_i+a_j\) cannot have order
\(\ge\tau-o(1)\). Thus \(\operatorname{ord}(\zeta-1)=o(1)\).
Indeed a positive lower bound on this order would make
\(\operatorname{ord}(\zeta^2+\zeta+1)=o(1)\) by reduction
near 1, and then \(\zeta^3\equiv1\) gives \(\zeta\equiv1\).
It follows that \(\zeta^2+\zeta+1\equiv0\), and likewise
\((\zeta^2)^2+\zeta^2+1\equiv0\).

As \(v'\) of (4) in Contact belongs to the primitive gradient
line at \(B\), (6) gives \(v'_j\equiv\zeta^2 v'_i\).
The removed gradient content divides \(|n|\), of order \(o(1)\).
Hence the nonnegative integer
\[
                        (v'_j)^2+v'_j v'_i+(v'_i)^2
\]
has order at least \(\tau-o(1)\). Its size is
\(X^{2\xi+o(1)}\) or less, so (8) forces \(v'_i=v'_j=0\).
In particular \(v'_k\ne0\), with order \(\le\xi+o(1)\).
The charge in (4) of Contact now gives
\[
              \operatorname{ord}(a_k/D-U_k)\ge 2\tau-\xi-o(1).
\]
Also \(v'_k U_b^2\equiv0\) for \(b=i,j\) by the line condition,
so both \(U_i,U_j\) have order at least
\((\tau-\xi)/2-o(1)\). Factoring the sum of cubes using
\(U_j+\zeta U_i\equiv0,\ \zeta^3\equiv1\), we obtain
\[
              \operatorname{ord}(U_i^3+U_j^3)\ge 2\tau-\xi-o(1).
\]
In detail \(U_j^3+\zeta^3 U_i^3\) gains twice the smaller
order from its quadratic factor, and
\((1-\zeta^3)U_i^3\) has at least the same order.
Therefore \(\operatorname{ord}(U_k^3-n)\ge2\tau-\xi-o(1)\).
The same holds with \(U_k\) replaced by \(a_k/D\), which is
\(p\)-integral by the charge estimate. The nonzero integer
\(a_k^3-nD^3\) has order at least \(2\tau-\xi+3d-o(1)\),
whereas its size is \(\le X^{3m/2+o(1)}\). This contradicts (8).

The contradiction rules out every denominator prime of the
recovered point. Thus the assumed nonrepresentation is impossible,
completing the finite-table implication.

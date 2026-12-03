# Two small positive rational cubes on each prescribed level

For all integers $n,k\ge1$ there is a positive rational triple on $X_n$ whose first and third coordinates are both below $1/k$, with one common denominator
$$
 d\le10^{32}n^{8/3}k^9.
$$
The theorem has no congruence condition on $n$. In integer form, `PositiveRoundedRichmondNearAxis.two_small_positive` produces positive $x,y,z,d$ satisfying $kx<d$, $kz<d$, $x^3+y^3+z^3=nd^3$ and $d^3\le10^{96}n^8k^{27}$. The pinned kernel checks every step with the three standard axioms. [PositiveRoundedRichmondNearAxis.lean](PositiveRoundedRichmondNearAxis.lean)

Use the [rounded Richmond polynomials](rounded_richmond_common_denominator.md) at $m=T^3n$, now with $T=1000k$, $r=\lfloor\sqrt[3]m\rfloor$, $g=-r$, $a=-3r+6$. They approach the regular real parameter above the coordinate axis. Indeed, for $P=\sqrt[3]m$, at $(a,g)=(-3P,-P)$ the affine triple is $(0,P,0)$, and the differential of its first and third coordinates in $(a,g)$ is
$$
 \begin{pmatrix}2/3&-1/3\\1/3&-2/3\end{pmatrix}.
$$
The offsets in the construction have the form $(6+3\delta,\delta)$, where $0\le\delta<1$. They therefore point strictly into the positive region for the two small coordinates. The exact proof uses only polynomial signs, with no Taylor error constants. Reverse the signs of the three projective numerators and the raw denominator $D$. At level $m$ the first affine coordinate lies in $(0,8)$, the third in $(0,4)$, the middle is positive and $-D<100000r^8$. To certify all seven inequalities, put $u=m-r^3$, $v=4r^2-u$, so $u\ge0,v>0$. Homogenize the formulas for $m=r^3+4r^2u/(u+v)$ by the positive factor $(u+v)^3$. On substituting $r=1000+h$, each slack polynomial has nonnegative coefficients in $h,u,v$ and a positive coefficient of $v^3$. This is checked by ring normalization. Divide the affine triple by $T$ to return to $n$, which creates the single denominator $-TD$.

## A one-sided approximation improvement

For every positive $n$ that is not a cube, take the exact slice $a=3g$ and $g=-S$, where $S$ is any positive rational just below $P=n^{1/3}$. Put $J=25S^6+nS^3+n^2$. The positive small coordinates on level $n$ are
$$
 X=\frac{(n-S^3)(125S^6+11nS^3-n^2)}{9S^2J},
 \qquad Z=\frac{3Sn(n-S^3)}J .
$$
The remaining coordinate follows from the full parametrization. By homogeneity, as $S/P\to1^-$ one has $X/(P-S)\to5/3$, $Z/(P-S)\to1/3$, and $Y/P\to1$, with a universal neighborhood of validity for fixed-factor bounds. For $S=h/q$ in lowest terms in that neighborhood, all reduced denominators divide
$$
9q h^2(25h^6+nq^3 h^3+n^2q^6)\ll n^{8/3}q^9 .
$$

There are two useful consequences for all $k$.

* **Effective, uniform in $n$ and $k$.** For $Q$ a sufficiently large absolute multiple of $(Pk)^{2/3}$, take consecutive fractions $h/q<P<j/s$ of Farey order $Q$, using a translation by the integer part of $P$. Both endpoints lie within one of $P$, so each rational endpoint $b/e$ has $|P-b/e|\gg P^{-2}e^{-3}$: the nonzero integer $|ne^3-b^3|$ is at least one. The gap equals $1/(qs)$, and $q+s>Q$, hence $s\ll P^2q^2$ and $q\ll P^2s^2$. Therefore $qs\gg Q^{3/2}/P$. The lower Farey neighbor has $0<P-h/q\ll P/Q^{3/2}$. Choosing the absolute constant large enough gives $0<X,Z<1/k$ with $d\ll n^{14/3}k^6$.
* **Fixed noncube $n$.** Roth's bound $|P-b/e|\gg_{n,\delta}e^{-2-\delta}$ gives $s\ll_{n,\delta}q^{1+\delta}$ and $q\ll_{n,\delta}s^{1+\delta}$ in the same Farey argument. Thus $qs\gg_{n,\delta}Q^{1+1/(1+\delta)}$. Taking $\delta$ small gives $d\ll_{n,\epsilon}k^{9/2+\epsilon}$ for every $k\ge1$. This last bound has an ineffective target-dependent constant. [Roth, *Rational approximations to algebraic numbers*](https://doi.org/10.1112/S0025579300000644)

When $n=P^3$ is an integer cube a separate identity gives $d\ll n k^4$. Let $T=3k$, $A=TP$, and take the triple
$$
 \left(\frac1T,\quad \frac{P(A^3-2)}{A^3+1},\quad
 \frac{2A^3-1}{T(A^3+1)}\right).
$$
Cubing proves the identity directly, all signs are positive, and the single common denominator $T(A^3+1)$ is $O(nk^4)$. The Farey, Roth and separate cubic-target refinements in this section are paper deductions.

For comparison there is a necessary pointwise growth condition. On each fixed noncube level, if two positive coordinates are $<1/k$ then for the remaining coordinate $b/d$ one has $0<P-b/d\ll_n k^{-3}$. Applying Roth at that remaining coordinate gives $d\gg_{n,\epsilon} k^{3/2-\epsilon}$. This is compatible with the upper estimates. Requiring all coordinates integral would make the two strict small-coordinate inequalities impossible for $k\ge1$.

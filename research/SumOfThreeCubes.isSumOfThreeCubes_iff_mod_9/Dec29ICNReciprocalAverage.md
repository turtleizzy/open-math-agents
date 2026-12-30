# Short averages with two reciprocal cubic congruences

Fix a nonzero integer \(\lambda\). The two applications use \(\lambda=1,8\).
Let \(A\) tend to infinity and put
\[
   W=A^\rho,\quad D=A^\delta,\quad Q=DW,\quad H=A^2W,
   \qquad .69<\delta<\rho<.71,\qquad 13\delta+4\rho<12.                 \tag{1}
\]
Both exponents can approach \(12/17\) from below. Let \(L\) be fixed,
with all prime factors of \(6\lambda\) included. Take three fixed classes
\(n_0,u_0,r_0\bmod L\), with \((r_0,L)=1\). Assume \(L\) contains all
primes at most \(B\), a sufficiently large fixed constant. The notation
\(e_m(x)\) means \(\exp(2\pi i x/m)\).

Fix a polynomial \(\Phi(n,u,r)\) over the integers divisible by \(r\),
such that, for \(p>B\) and every \(n\) modulo \(p\),
\[
         h_p(n)=p^{-2}\#\{(u,r)\bmod p:\Phi(n,u,r)=0\bmod p\}\le C/p .   \tag{2}
\]
Here \(B>2C\). Let \(Z=A^{1/f}\) where \(f=f(A)\to\infty\) and
\(f\le\sqrt{\log\log A}\). Use intervals \(I_r\subset[W,2W]\) and
\(I_u\subset[A-O(W),A+O(W)]\) of lengths comparable to \(W\). Count
\[
 \begin{gathered}
 d=d_1d_2,\quad r\in I_r,\ u\in I_u,\quad d\mid u,\quad (r,u)=1,
 \quad (r,u)\equiv(r_0,u_0)\pmod L,\\
      r\mid n-u^3,\qquad d\mid n+\lambda r^3,\qquad
      p\nmid\Phi(n,u,r)\quad(B<p\le Z).                              \tag{3}
 \end{gathered}
\]
The two \(d_i\) are primes respectively in
\([Q^{1/3},16Q^{1/3}]\) and \([D Q^{-1/3},16D Q^{-1/3}]\).
These ranges are disjoint for large \(A\), and both lie above \(A^{1/6}\).

**Theorem.** On any interval of length comparable to \(H\) at distance
\(O(H)\) from \(A^3\), among integers \(n\equiv n_0\bmod L\), the
fraction with fewer than \(A^{(\rho-\delta)/2}\) hits in (3) is
\[
                              O_C(1/B)+o(1).
\]
The first constant may also depend on the fixed interval shape bounds.
All fixed congruence data and \(B\) are allowed in the little-oh. The
result is uniform in the intervals with those shape bounds.

The advance over counting each pair of simultaneous residue classes by
length divided by modulus plus a constant is the inequality in (1).
That counting would require \(2\delta+\rho<2\). We use differencing
in just one variable after Poisson summation over the target. The proof
is on paper. The application to rational cube sums and the scope of the
Lean checks are in [the denominator paper](Dec29ICNReciprocalHeights.md).

## Indices and the probability space

Write an index \(i=(r,d,u)\) satisfying the range and class conditions
and \(d\mid u\). For now even \((r,u)=1\) is omitted. Set
\[
  m_i=rd,\qquad b_i=u^3-\lambda r^3,\qquad
  K=\#\{i\},\qquad \mu=\sum_i 1/m_i.
\]
The two congruences in (3) are together \(n\equiv b_i\bmod m_i\)
if \((r,d)=1\). Always count using this last single congruence.
Since the two prime ranges have the elementary Chebyshev lower and upper
bounds, and there are \(\asymp_L W/d\) choices of \(u\) for each \(d\),
\[
       K\asymp_L W^2/\log^2 A,\qquad
       \mu\asymp_L W/(D\log^2 A).
\]
Here and below all progression counts and fixed shape constants are
understood in these estimates.

Use a smooth nonnegative weight \(w((n-A^3)/H)\) of compact support,
at least one on the interval, and restrict to \(n\equiv n_0\bmod L\).
Normalize to probability. Its mass before normalization is asymptotic
to \((H/L)\int w\), with relative error smaller than any power of
\(A^{-1}\) by Poisson summation. All bounds below persist if the
center or endpoints vary within the stated ranges.

## The exponential-sum estimate

Put \(J=Q^2/H\). We first describe the nonzero frequencies from a pair
of indices
\[
                   i=(r,d,u),\qquad j=(s,t,v).
\]
For this section \((r,d)=1\). Suppose
\[
   g=(rd,st)\le A^{1/6},\quad q=rd/g,\quad s=g l,\quad (lt,q)=1 .
\]
Indeed \(g\mid r,s\) since the primes of \(d,t\) are larger. Common
congruences are possible only if \(g\mid b_i-v^3\). Write
\(b=(b_i-v^3)/g\). We may impose a residue on \(l\) modulo
\(k_s=A^{o(1)}\) coprime to \(q\), and on \(n\) modulo \(k=A^{o(1)}\)
coprime to \(rdst\), where \(k\mid k_s\). For the sieved pairs we
will have \(g=1\). For the other pairs we can take \(k=k_s=L\).
In each case the residue on \(l\) fixes it modulo \(k\).

The progression for \(n\) with the three conditions has step \(k rd t l\).
To obtain the Poisson phase write \(n=b_j+st z\). Then
\[
 z\equiv (b+\lambda g^2 l^3)\overline{lt}\pmod q,
 \qquad z\equiv(n_*-b_j)\overline{st}\pmod k,
\]
where \(n_*\) is the added residue and inverses are in the indicated
rings. For frequency \(a\ne0\), the variable phase, apart from a
constant modulo \(k\), is
\[
 e_q\!\left(a\overline{kt}
       \left(\lambda g^2l^2+b\,\bar l\right)\right)
 \exp\!\left(2\pi i a\,\frac{b_j-A^3}{k rd t l}\right).                \tag{4}
\]
Indeed \(n=b_j+st z\) and the first phase in \(z\) has denominator
\(qk\). There is no condition that \(g\) be coprime to \(q\).
In the second exponential \(|b_j-A^3|\ll H\), and the derivatives
of \(b_j\) with respect to \(l/(W/g)\), of every fixed positive order,
are \(O(H)\) since \(W^3\le H\). Including the Fourier transform of
\(w\) and the normalized progression factor, the smooth part therefore
has supremum plus total variation at most
\[
    \ll_{L,w} \frac{g}{Q^2}\big(1+|a|g/(C_1 k J)\big)^{-3}             \tag{5}
\]
with an absolute shape constant \(C_1\). This follows also on a partial
interval by the rapid decay of the Fourier transform and its derivative.

Here is a bound for the first exponential of (4) summed over any
subinterval in \(l\) of the prescribed range and class with \((l,q)=1\).
Put \(Y=W/g\), \(q_1=d_1,\ q_2=q/q_1\), and
\(r_*=\prod_{p^e\parallel r,\ e\ge2}p^e\).
Then the bound is
\[
 A^{o(1)}\,Y^{1/2} Q^{1/6}
  \left(r_*\cdot (|a|,q_2)\cdot (b_i-v^3,\operatorname{rad}q_2)
  \right)^{1/4}.                                                      \tag{6}
\]
In fact \(q_1\asymp Q^{1/3}\), \(q_2\asymp Q^{2/3}/g\),
\((q_1,q_2)=1\), and \(q_1\ll Y\ll q_2\) with power margins.
Shift the summation variable in its class by \(h k_s q_1\), writing
\(f(l)=\lambda g^2 l^2+b/l\). The phase modulo \(q_1\) cancels.
The elementary differencing inequality bounds the square of the sum by
\[
 \ll Y k_s q_1+
        k_s q_1\!\sum_{1\le h\ll Y/(k_s q_1)}
       \left|\sum_l^*
          e_{q_2}\big(a\overline{kt q_1}
               ( f(l+h k_s q_1)-f(l) )\big)\right|.                  \tag{7}
\]
One can split the original sum into its classes modulo \(k_s q_1\),
apply Cauchy and expand the squares. The star keeps both arguments in
the original interval and unit conditions, still in the single class
modulo \(k_s\). Removing the condition at \(q_1\) costs
\(O(1+Y/q_1)\) per inner sum, smaller than \(O(q_2^{1/2})\).

Complete each remaining inner sum modulo \(q_2\) in the progression
of step \(k_s\), with the usual \(O(\log(2q_2))\) completion loss by
the geometric series estimate. At a prime \(p\parallel q_2\) away
from \(a h (b_i-v^3)\), the phase, including any linear Fourier twist,
is a linear polynomial plus a nonzero multiple of
\(1/(l(l+h k_s q_1))\). Both poles are simple, so the standard Weil
bound for one-variable additive character sums of rational functions
is \(O(\sqrt p)\). The two omitted residues are the poles. A function
with a simple pole cannot be an Artin-Schreier difference plus a
constant, as the pole orders of such differences are multiples of \(p\).
At every other prime power take the trivial bound. By CRT the completed
estimate is
\[
  \ll A^{o(1)} q_2^{1/2}
  \left(r_*\,(h,q_2)(|a|,q_2)
       (b_i-v^3,\operatorname{rad}q_2)\right)^{1/2}.
\]
Every nonsquarefree prime-power factor of \(q_2\) comes from \(r_*\).
Now \(\sum_{1\le h\le U}(h,q_2)^{1/2}\le U\tau(q_2)\) by divisor
summing, proving (6).

Combining (5) and (6) by partial summation and summing frequencies
uses
\[
 \sum_{a\ne0}(a,q_2)^{1/4}(1+|a|/T)^{-3}
        \ll T\tau(q_2)\qquad(T>0).
\]
For each fixed \(i,g\) we sum the last gcd factor of (6) over all
\(t,v\). Each \(v\) allows at most \(\tau(v)\) choices of \(t\).
A squarefree \(m\mid q_2\) gives at most \(3^{\omega(m)}\) roots of
\(v^3\equiv b_i\bmod m\), even if \(b_i\) is a nonunit. Thus the
total is at most
\[
       A^{o(1)}\sum_{m\mid\operatorname{rad}q_2}m^{1/4}(W/m+1)
                  \le W A^{o(1)} .
\]
Also \(\sum_{r\le2W} r_*^{1/4}\ll W\) by summing \(m^{-3/4}\)
over powerful \(m\), a convergent series since \(m=a^2 b^3\) there.
There are at most \(\tau(r)\) possible \(g\) for each \(i\). Hence
the total error from nonzero frequencies is bounded by
\[
   \ll \mu^2 A^{o(1)} \frac{J Q^{1/6}}{\sqrt W}
       =\mu^2 A^{(13\delta+4\rho-12)/6+o(1)} .                      \tag{8}
\]
For example the factors before the averages and divisor counts are
\((g/Q^2)(J/g)\sqrt{W/g}\,Q^{1/6}\) per \(i,t,v,g\). These estimates
are uniform in additional congruences as above and survive summation
over \(A^{o(1)}\) such choices. The error (8) is power-saving by (1).

## The small-prime sieve

We give details so only elementary prime estimates are needed in
this step. Suppose local bad events at primes \(B<p\le Z\) have
probabilities \(0\le h(p)\le 2C/p<1\), independently in a model.
Use the prime blocks
\[
       Z^{2^{-j-1}}<p\le Z^{2^{-j}}\qquad(j=0,1,\ldots)
\]
intersected with the prime range. In each block the sum of the
probabilities is \(O_C(1)\) by the elementary prime-counting upper
bound and partial summation. Thus the model survival product in the
block is bounded below by a positive constant depending at most on
\(C\), taking \(B>4C\). Over all blocks the product is
\(\gg_C (\log Z)^{-O_C(1)}\).

Put \(l_j=2(\lfloor\sqrt f\rfloor+j+1)\). If \(w_j\) bad events
occur in block \(j\), use the upper and lower inclusion-exclusion
sums \(U_j,L_j\) through \(l_j,l_j-1\) respectively. Then \(U_j\)
is nonnegative and \(U_j-L_j=\binom{w_j}{l_j}\).
Pointwise upper and lower bounds for simultaneous survival are
\[
      U=\prod_j U_j,\qquad
      V=U-\sum_j (U_j-L_j)\prod_{i\ne j}U_i .
\]
This follows by telescoping, replacing each unused true indicator
by its upper bound in the error. Both expressions expand into
linear combinations of divisibility tests at squarefree moduli
\[
          m\le Z^{\sum_j 2^{-j}l_j}=A^{o(1)}
\]
with coefficients bounded by one plus the number of nonempty blocks.
In the independent model their expectations both equal
\((1+o(1))\prod_p(1-h(p))\). Indeed the expected difference in a block
is at most \(C_2^{l_j}/l_j!\) with fixed \(C_2\), whose sum over \(j\)
tends to zero. Dividing by each block's survival probability costs
only a bounded factor.

## First moment

Let \(T(n)\) count (3). Take
\[
   \alpha_p=\mathbb E_{a\bmod p}(1-h_p(a)),\qquad
   \beta_p=\mathbb E_{a\bmod p}(1-h_p(a))^2,\qquad
   V_1=\prod_{B<p\le Z}\alpha_p,\quad V_2=\prod_{B<p\le Z}\beta_p .
\]
In the notation \(\mathbb E(1-h)^2\) the square is inside the
expectation. The products are at least negative powers of \(\log A\).

First omit the condition \((r,u)=1\). For a divisibility test modulo
\(m=A^{o(1)}\) from the sieve, the main term for each \(i\) is
\(1/m_i\) times the probability of the test at independent uniform
\(n\bmod p\), with the given \(r,u\), for \(p\mid m\).
Indeed \(p\mid m_i\) implies \(p\mid r\), in which case the bad event
is automatic. All remaining primes are coprime to \(Lm_i\), so this
main term follows from an ordinary progression count with total error
\(O_L(K A^{o(1)}/H)\) over all tests, a power saving compared with
\(\mu\). With weight \(1/m_i\), each \(r,u\) is uniform modulo \(m\)
to a power saving, independently for fixed \(d\). This follows by
progression counting, with partial summation in \(r\), since the two
lengths in the original progression variables are \(\gg_L W\) and
\(\gg_L W/D\) and \((m,Ld)=1\). It remains true on summing over the
\(A^{o(1)}\) choices of residues and moduli. Thus both sieve bounds
give the first moment \((1+o(1))\mu V_1\).

An omitted index failing \((r,u)=1\) after the sieve has a prime
\(p>Z\) dividing both. For each fixed \(d,u\), the fraction of
\(r\)'s is \(O_L(\log A\,(1/Z+1/W))\) by summing over the prime
divisors of \(u\). A single progression has probability \(O_L(1/Q)\).
This costs \(o(\mu V_1)\), proving
\[
                              \mathbb E T=(1+o(1))\mu V_1.          \tag{9}
\]

## Second moment for coprime moduli

In the pairs with \((m_i,m_j)=1\), keep \((r,d)=1\), drop
\((r,u)=1,(s,v)=1\) in the upper bound, and sieve with \(U\) for the
product of the two bad-event polynomials. For each test modulus \(m\)
its expected contribution for a pair has main term
\(1/(m_i m_j)\) times the probability of the test in the model with
a **single** independent uniform \(n\bmod p\) for each \(p\mid m\).
Again if \(p\) divides either modulus the event is automatic.

For clarity, this main term has error summable by (8). Fix \(i,t,v,m\).
For primes of \(m\) dividing \(r\) remove the test without imposing
anything on \(s\). For the remaining primes first split \(s\) into
classes. When \(p\mid s\) there is no test left on \(n\). Otherwise
split \(n\) into the allowed classes. Together with the original
classes at \(L\), this gives exactly the moduli \(k,k_s\) in (4)
with \(g=1\). The unit condition \((s,rd)=1\) is retained in (6).
The zero frequency gives the stated main term and the nonzero ones
satisfy (8).

The sum of upper-sieve main terms for any pair is nonnegative,
being an expectation of \(U\). We may thus enlarge this main sum
to **all** pairs, using the same model formula. The weighted
equidistribution of \(r,u,s,v\) modulo the test moduli follows as
for (9), now on a product of two independent index sets. Given
\(n\bmod p\), the model survival probability at \(p\) is consequently
\((1-h_p(n))^2\). The contribution of the coprime pairs is at most
\[
                               (1+o(1))\mu^2 V_2.                   \tag{10}
\]

## Shared primes

For actual hits in (3), \((m_i,m_j)>1\) implies \(g=(m_i,m_j)>Z\),
since \(r,s\) avoid every prime at most \(Z\). For compatible
congruences and given \(i,g\) we claim that the number of choices
of \(j\) is at most
\[
                  (W/g+1)^2\exp(O(\log A/\log\log A)).               \tag{11}
\]
Here \(g\mid rd\), \((r,u)=1\), and \((b_i,m_i)=1\) by the factor
\(6\lambda\) in the set of primes avoided by the moduli. In fact
at primes of \(r\) the residue is \(u^3\), and at the large primes of
\(d\) it is \(-\lambda r^3\). Write \(g=g_1g_2\) with
\(g_1\mid s,\ g_2\mid t,\ (g_1,g_2)=1\). Then
\[
  s=0,\quad v^3=b_i\bmod g_1,\qquad
  v=0,\quad -\lambda s^3=b_i\bmod g_2 .
\]
These specify both \(s,v\) in at most \(3^{\omega(g)}\) pairs of
classes modulo \(g\) by simple-root lifting. The number of splits
and the number of choices of \(t\mid v\) satisfy the standard
divisor bound displayed in (11). This proves the estimate.

For \(g>A^{1/6}\) the joint progression has probability
\(O_L(g/Q^2+1/H)=O_L(g/Q^2)\), since \(J<A^{1/6}\).
For \(Z<g\le A^{1/6}\) keep \((r,u)=1\) and majorize by the unsieved
joint progressions with this exact \(g\), dropping conditions on
\((s,v)\) and the small-prime sieve. Now \(g\mid r,s\), so (11)
still applies with \(g_1=g,g_2=1\). The main term is \(O_L(g/Q^2)\)
per compatible pair, and (8) controls the aggregate error with
\(k=k_s=L\).

By (11), summing the main bounds over the divisors of \(m_i\)
and then over \(i\) costs at most
\[
      \mu^2 \exp(O_L(\log A/\log\log A))
       \left(1/Z+1/W+D/W\right)=o(\mu^2 V_1^2).                     \tag{12}
\]
Indeed the three terms come from \(g(W/g+1)^2/W^2\) and \(g\ll Q\).
Our upper restriction on \(f\) makes the logarithmic divisor loss
harmless.

## Conclusion

The variance of \(1-h_p(a)\) is \(O_C(p^{-2})\) by (2). Thus
\[
       \frac{V_2}{V_1^2}
           \le\prod_{p>B}(1+O_C(p^{-2}))=1+O_C(1/B).
\]
Combine (9), (10), (12) and Chebyshev's inequality. The threshold
\(A^{(\rho-\delta)/2}\) is \(o(\mu V_1)\). Passing from the weighted
bound to the stated interval costs only a fixed shape constant,
independent of \(B,L\), which proves the theorem.

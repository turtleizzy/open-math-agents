# Short vectors on a tangent branch and logarithmic bounds

Use the notation of [Moving](Dec29FXMoving.md). Write
\(r(m)=\omega(m)\) for the number of distinct prime factors and
\(P(m)=\operatorname{rad}(m)\). Constants can depend on the level,
the local choices and the stated fixed parameters.

**Results.** Assume \(n\ne0\) and \(n\bmod9\notin\{4,5\}\).

* In the [finite-prime construction](Dec29Seven.md), let \(r_0\)
  be the number of distinct primes of the chosen denominator. For
  almost every local choice, one can take
  \[
       \|T(q)\|\ll_\epsilon
                 q^{7/5}(2+\log q)^{2r_0/5+\epsilon}
                  \qquad(q\ge1,\ \epsilon>0).                       \tag{1}
  \]
* In the [construction with nonrational limits](Dec29FXMoving.md)
  choose the departure exponents \(h_p\ge 2^{p^2}\) at the selected
  split primes. For almost every local choice, one can take
  \[
       \|T(q)\|\ll q^{7/5}(2+\log q)^{2r(B)/5+2}.                      \tag{2}
  \]
  Here \(B\) is the active modulus of that construction. Thus for
  **any** prescribed function \(L(q)\to\infty\) we can take
  \(\|T(q)\|\ll q^{7/5}(2+\log q)^{L(q)}\), by choosing the
  departure exponents sufficiently large. The squared entries
  of the limit remain linearly independent over \(\mathbb Q\)
  at a set of primes of relative density \(1/2\).

The construction at a cube may instead use its constant integral
representative for (1). For (2) use the specified rational node.
The estimates concern a single compatible family on every positive
modulus, with the square-precision cubic congruence in Moving. They
do not give the \(4/3\) threshold or an integral point.

## The counting improvement

The key input is the local determinant argument in
[SevenLower](Dec29SevenLower.md#A-sharper-count-in-the-dual).
We apply it to both lattices, simultaneously at many primes.
At precision \(B=N^2\), put \(D=D(N),\ S=G D\), where
\((G,N)=1\). Allow \(S\le N^{51/100}\), \(N\ge2\). Use (6) and
(7) of Moving for the lattices at each allowed \(\tau\bmod N\).
Write their minima as \(\lambda_{\tau,G},\mu_{\tau,G}\).
All estimates \(N^{o(1)}\) below are uniform in this range.
In particular \(P(N)=N^{o(1)}\) by (3) of Moving since \(D\le S\).
In the finite-prime version simply set \(D=1,\ t_0=0\),
\(f(\xi)=g(\xi)\) and \(P(N)\ll1\).

We claim
\[
 \sum_\tau\lambda_{\tau,G}^{-1}
     \ll N^{o(1)}S^{1/3}\sqrt D,\qquad
 \sum_\tau\mu_{\tau,G}^{-1}
     \ll N^{o(1)}(G^{-1/3}+D/\sqrt N).                            \tag{3}
\]
The different roles of \(G\) follow from the same determinant
argument, with one change. For a primal vector \((m,j,k/S)\)
we use the integer row \((m,j,k)\), so the real determinant
bound costs \(S\). For a dual row \((a,b,c)\), every \(c\) is
divisible by \(S\), giving a gain on the divisibility side.

### A local test for noncollinearity

Let \(p\ge5\). Let \(H\) have integral Taylor coefficients on a
single residue class in \(\mathbb Z_p\), with \(H''\) a unit there.
Take three rows
\[
              (1, D_* x_i, H(x_i))+(0,\epsilon_i,\delta_i),
              \qquad \epsilon_i,\delta_i\in p^{2e}\mathbb Z_p,
\]
where \(x_i\) belong to that class, \(e\ge1,\ v_p(D_*)=h\ge0\).
If the \(x_i\) are pairwise distinct modulo
\(p^{e-\lfloor h/2\rfloor}\), then the determinant is nonzero.
Indeed put \(d_{ij}=v_p(x_i-x_j)\). Before errors its valuation is
\[
                         h+d_{12}+d_{13}+d_{23}.
\]
The determinant divided by \(D_*\) and the Vandermonde product
is a unit. On expanding \(H\) at \(x_1\), the quadratic coefficient
is a unit and every higher term contributes a polynomial divisible by
\(p\), by division of a difference of powers. Terms linear in one
error in row \(i\) have valuation at least \(2e+d_{jk}\), and terms
with two errors have valuation at least \(4e\). Both are strictly
larger by the assumed distinctness. Multiplying rows by nonzero
scalars does not affect this test.

### Primal clustering

If \(m=0,\ j\ne0\), then \(N\mid j\). If \(m=j=0\), the parameter
\(\delta\) of (6) is divisible by \(N/(N,D)\), so \(k\) is divisible
by \(N^2/(N,D)\). Its contribution to the sum of reciprocal minima
is therefore at most \(S D/N\), bounded by \(S^{1/3}\sqrt D\)
since \(S\le N^{51/100}\). We can also discard all minima at least
\(N\) at a total cost of one.

Fix \(1\le Y<N\). For each remaining witness of size at most \(Y\)
put \(l=(m,N)\), so \(l\le Y,\ l\mid j,k\).
Let \(K\mid N/l\) and group the residues \(\tau\) by their image
modulo \(K\). For three witnesses with this same \(l\) and same
image, the determinant of the integer rows is divisible by
\((lK)^3\). Here are details. Use a common allowed lift \(v\)
of the class modulo \(K\), chosen from its witnesses. For each row
put
\[
           B_1=j-m t_v,\qquad C_1=k-Gm f_v .
\]
Then \(lK\) divides both entries and
\[
                   lK^2\mid D C_1-G f'_v B_1 .
\]
Indeed (6) gives these relations at the varying \(\tau\) using
\(N\mid N\delta\) and \(lK\mid N\). At the common \(v\) the
additional terms in the last relation contain \(m(\tau-v)^2\)
or \(N\delta(\tau-v)\) by Taylor expansion. All these statements
are at primes of \(N\) and use integral representatives to the
needed precision. Since \((D,Gf'_v,N)=1\), an integral change of
the last two columns with determinant coprime to \(N\) gives columns
divisible by \(l,\ lK,\ lK^2\). This proves the divisibility.

The determinant has size at most \(6 S Y^3\). Put
\(Z=2S^{1/3}Y/l\). If \(Z\ge N/l\), the trivial bound \(N\)
on the number of \(\tau\) is at most \(2 S^{1/3}Y\).
Otherwise take \(K\) with
\[
       Z<K\le P(N)Z,\qquad P(N/l)\mid K,\qquad K\mid N/l .
\]
Start at \(P(N/l)\) and multiply by prime factors successively until
the strict lower bound holds. Thus the determinant vanishes in
each class.

Fix \(p^e\parallel N/l\) and put \(h=v_p(D)\).
At this prime divide each row by \(m\), subtract \(t_0\) from
its second coordinate and divide its third coordinate by \(G\).
These are common column operations after row normalization.
The resulting rows have the form of the local test with
\[
                       x_i=\tau_i+N\delta_i/m_i,\quad
                       H=f,\quad D_*=D.
\]
Indeed \(x_i\equiv\tau_i\bmod p^e\), and divisibility of
the errors by \(p^{2e}\) follows from (6) and Taylor expansion.
The derivative \(f''\) is a unit because \(f'\) is an isometry
on a residue class. The test therefore allows at most two values
of \(\tau\bmod p^{\max(0,e-\lfloor h/2\rfloor)}\).
All the \(\tau\) in the class modulo \(K\) have the same residue
modulo \(p\), as required.

Combining primes, there are at most
\(2^{r(N)}l\sqrt D\) choices of \(\tau\bmod N\) per class.
Multiplication by \(K\), summing \(l\mid N\), and using the divisor
bound gives
\[
 \#\{\tau:\text{a primal witness with }m\ne0\text{ has size }\le Y\}
            \ll N^{o(1)} S^{1/3}\sqrt D\,Y .                       \tag{4}
\]
A dyadic summation of the reciprocal minima gives the first part of
(3), since every nonzero vector has size at least one.

### Dual clustering

A nonzero vector of (7) with \(c=0\) has size at least
\((N/d)\rho_\tau(N)\), where \(d=(D,N)\) and \(\rho_\tau\) uses
\(t_\tau\). This follows by cancelling \(N/d\) in the first two
coordinates, as in Moving. By (4) there,
\(\sum_\tau1/\rho_\tau(N)\ll N^{1/2+o(1)}\).
The contribution of horizontal witnesses to (3) is therefore
\(\ll D N^{-1/2+o(1)}\).

For each remaining witness of size at most \(Y\), use the columns
\[
                 A=a+t_0 b,\qquad B_1=D b,\qquad C_1=c/D.
\]
Their determinant equals that of the original rows. This equality
is over each local field, sufficient to transfer divisibility.
Let \(l=(C_1,N)\); thus \(l\mid A,B_1\) locally at primes of \(N\)
by (7). For fixed \(l\), group by \(\tau\bmod K\) for \(K\mid N/l\).
As before use one common lift \(v\) in each group. Then
\[
 lK^2\mid A+v B_1+f_v C_1,\qquad
 lK\mid B_1+f'_v C_1,\qquad l\mid C_1.
\]
These follow by Taylor expansion about \(\tau\) since \(l K\mid N\).
Thus the determinant is divisible by \((lK)^3\). It is also
divisible by \(G\), coprime to \(N\), since \(G\mid c\).
Its size is at most \(6Y^3\).

Now use \(Z=2Y/(l G^{1/3})\) in the choice of \(K\).
Here \(Z\ge1\) since \(G\mid C_1,\ l\mid C_1,\ (G,l)=1\).
If \(Z\ge N/l\), use the trivial count \(N\le2Y/G^{1/3}\).
Otherwise the preceding two divisibilities force each determinant
to vanish. For \(p^e\parallel N/l\) we have
\(v_p(C_1)=v_p(l)\). Put \(s=-B_1/C_1\). By (7)
\[
 s\equiv f'(\tau)\bmod p^e,\qquad
                  A/C_1\equiv s\tau-f(\tau)\bmod p^{2e}.
\]
On the relevant residue class let \(\xi(s)\) be the inverse of
\(f'\), so \(\xi(s)\equiv\tau\bmod p^e\). The function
\(H(s)=s\xi(s)-f(\xi(s))\) has integral Taylor coefficients and
\(H''(s)=1/f''(\xi(s))\) is a unit. Taylor expansion gives
\(A/C_1\equiv H(s)\bmod p^{2e}\). Apply the local test with
\(D_*=1\) to the rows \((1,s,A/C_1)\). Since the derivative map
is an isometry, at most two residues of \(\tau\bmod p^e\) are
possible in each group. The resulting bound, after summing over
\(l\mid N\), is
\[
 \#\{\tau:\text{a dual witness with }c\ne0\text{ has size }\le Y\}
                  \ll N^{o(1)}Y/G^{1/3}.
\]
Sum dyadically up to \(N G^{1/3}\) and use the trivial count
for larger minima. This gives the second part of (3).

### Probability estimate

With \(U\le N^{51/100}\) and \(0<R\le N^{6/5}U^{-2/5}\), count (12)
of Moving for \(S=GD\) in \([U,2U)\) with \(S\le N^{51/100}\).
As there, every vector determines at most one \(\xi\bmod N^2\)
at fixed \(G\). Sum the lattice bound (8) there using (3).
The total of the first three terms is
\[
 \ll N^{o(1)}
 \left(
    NU/D+ R U^{4/3}/\sqrt D+
       \frac{R^2 U}{N}\left((U/D)^{2/3}+U/\sqrt N\right)
 \right)\ll N^{19/10+o(1)} .
\]
For the last inequality the respective exponents are bounded by
\(1.51,\ 1.676,\ 1.842,\ 1.512\), using \(U\le N^{0.51}\).
The last term of (8) contributes \(O(R^3 U^2/(D N^2))\).
Dividing by the number of allowed \(\xi\bmod N^2\), at least
\(c^{r(N)}N^2/C\) for some constants \(c>0,\ C\ge1\), gives
\[
 \Pr[\text{a witness in this range}]
 \ll N^{-1/11}+ C_1^{r(N)}
                         \frac{R^3 U^2}{D N^4}.                    \tag{5}
\]
In particular the losses \(N^{o(1)}\) in the cluster bounds affect
only the power-saving term.

## The finite set of variable primes

Take \(r_0\ge1,\ \gamma>2r_0/5,\ L(B)=(2+\log B)^\gamma\).
All moduli \(B\) below are supported on the fixed \(r_0\) primes.
In (4) of Moving, one can replace \(B^{o(1)}\) by a constant,
since the only divisor loss is
\(\sum_{l\mid B}1/l\le\prod_{p\mid D_0}(1-1/p)^{-1}\).
As \(\sum_B L(B)^{-5/2}<\infty\), almost surely
\[
                       \rho(B)\gg\sqrt B/L(B)^{5/4}.                \tag{6}
\]
The summability follows by grouping exponent tuples by their sum
\(m\). There are \(O((1+m)^{r_0-1})\) tuples at that sum.

In (5) take
\[
          R=N^{6/5}U^{-2/5}/L(N),\qquad
                      U\le C_2 \sqrt N L(N)^{5/8}.
\]
For every fixed \(C_2\) this is within range for large \(N\).
Sum over dyadic \(U\) using the geometric sum of \(U^{4/5}\).
The total probability is
\(\ll N^{-1/11}\log N+L(N)^{-5/2}\), summable.
Thus almost surely there are no such witnesses at large \(N\).
We may do this for every positive integer \(C_2\) and for a
countable sequence \(\gamma\downarrow2r_0/5\).

To pass to \(q=SB\), first use the plane construction of Moving
whenever \(S\ge B^{1/4}L(B)^{5/8}\). It gives height
\(\ll q B/\rho(B)\ll q^{7/5}L(B)\) by (6). Otherwise work in the
gradient lattice \(\Lambda\). If \(m=j=0\) in (14) of Moving,
\(|k|\ge B\ge q^{3/5}/L(B)\). Otherwise perform the same reduction
to \(B'\mid B,\ (m',B')=1\), retaining \(S\).
The required lower bound at that stage is
\[
  \max(S|m'|,S|j'|,|k'|)\gg (S B')^{3/5}/L(B').                    \tag{7}
\]
If \(S\ge (B')^{1/4}L(B')^{5/8}\) use (6) at \(B'\).
Otherwise write \(B'=N^2 b\) with squarefree \(b\), now bounded.
The exclusion from (5) applies with a sufficiently large fixed
\(C_2\), since \(L(B')\ll L(N)\). This gives (7) with a constant
to cover bounded \(N\). Restoring the cancelled divisor gives
\(\min(\Lambda)\gg q^{3/5}/L(B)\). Transference and rounding
as in Moving prove (1).

## A positive density of variable primes

Put
\[
     L(B)=(2+\log(D(B)B))^{2r(B)/5+2},\qquad
     J(N)=(2+\log(D(N)N))^{r(N)/3+1}.
\]
Both functions are nondecreasing under divisibility.
For \(h_p\ge2^{p^2}\) at the selected split primes, we have
\[
       P(B)\ll 2+\log(D(B)B),\qquad
       r(B)=O(1+\sqrt{\log(2+\log(D(B)B))}).
\]
Indeed if \(p\) is the largest selected split prime in the support,
the product of selected split primes is at most \(p^p\).
The primes of \(D_0\) affect only the constants.
In particular \(L(B)=(D(B)B)^{o(1)}\).

The bound (6) holds with this \(L(B)\). The probability of failure
of the corresponding unit-constant inequality is
\(\ll C^{r(B)}L(B)^{-5/2}\) by the proof of (4) of Moving.
For a fixed support of size \(r\ge1\) and
\(m=\sum_{p\mid B}(h_p+v_p(B))\), the number of exponent tuples
is at most \(m^{r-1}\). The total probability at this \(m\)
is therefore \(O(C_3^r m^{-6})\). For largest selected split prime
\(p\), we have \(m\ge 2^{p^2}\), with at most \(O(2^p)\) supports
and \(r\le p+O(1)\). Hence the sum converges, also including
supports consisting only of primes of \(D_0\).

In (5) use
\[
       R=\frac{N^{6/5}U^{-2/5}}{J(N)\max(1,U/\sqrt N)^{4/15}}.
\]
The total over dyadic ranges up to \(N^{51/100}\) is
\[
     \ll (1+\log N)\left(N^{-1/11}+
                 \frac{C_1^{r(N)}}{D(N) J(N)^3}\right).
\]
The first term is summable over relevant \(N\), since
\(D(N)\le N^{51/100}\) is necessary for any nonempty range,
and (3) of Moving applies. The second term is summable by the
same exponent-tuple argument just given. In detail, at fixed
support and \(m\) it costs at most \(O(C_4^r m^{-3})\)
even without the \(D(N)\) in the denominator.
We again exclude all such witnesses for large \(N\), almost surely.

Use the same plane threshold and reduction leading to (7), with
the new \(L(B)\). At \(B'=N^2b\) and
\(S<(B')^{1/4}L(B')^{5/8}\), use \(D'=D(B')\le S\).
It follows that \(S\le (B')^{1/4+o(1)}\),
\(b\ll 2+\log(D'B')\), and \(S\le N^{51/100}\) for large \(B'\).
In particular bounded \(N\) here has bounded \(B',S\).
The exclusion from (5) gives a lower bound
\[
               \gg\frac{(S N^2)^{3/5}}
                              {J(N)\max(1,S/\sqrt N)^{4/15}} .
\]
This implies (7), since
\[
 \begin{split}
 b^{3/5}J(N)\max(1,S/\sqrt N)^{4/15}
 &\le b^{2/3} J(N)L(B')^{1/6}\\
 &\ll L(B').
 \end{split}
\]
For the last comparison use
\(J(N)\le (2+\log(D'B'))^{r(B')/3+1}\) and the bound on \(b\).
Thus (2) follows by the same rounding, since \(D(B)B\le q\).
The representative of minimum size at each modulus works in both
regimes. For any prescribed \(L(q)\to\infty\), now denoting the
function in the statement, at each selected split prime \(p\)
enlarge \(h_p\) so that
\[
    L(q)\ge 2(p+\omega(D_0))/5+2 \qquad(q\ge p^{h_p}).
\]
Using the largest active split prime proves the claimed version
of (2).

## Lean coverage

[ClusterJets](Dec29FXClusterJets.lean) verifies the integral determinant
divisibility for three common-class witnesses in both the primal
and dual Taylor lattices. The hypotheses supply the finite derivative
and Taylor congruences and, on the primal side, the invertible column
combination. [ClusterLocal](Dec29FXClusterLocal.lean) verifies the
nonzero determinant test for arbitrary integral Taylor polynomials
at the first point, with exact valuations of the three differences
and of \(D_*\), and arbitrary perturbations divisible by \(p^{2e}\).
This tests each finite truncation after centering. The passage to
local series, normalization, combination of prime powers, counting
and almost sure height estimates are on paper.

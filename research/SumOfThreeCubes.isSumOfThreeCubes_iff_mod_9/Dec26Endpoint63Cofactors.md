# Division chains on prime multiples of any admissible target

Fix \(N,M,R\ge1\) and \(r\) prime to \(M\). Choose a unit class \(r_3\) at three agreeing with \(r\bmod 3^{v_3(M)}\), with \(Nr_3\not\equiv\pm4\bmod9\). This is the necessary condition at three for a prime \(p\ne3\) in the progression to have admissible level \(Np\). Suppose \((R,6)=1\). For each prime \(q\mid R\), impose the following conditions.

* If \(q\mid N\), require \(q^3\mid N\).
* If \(q\nmid N\) and \(q\mid M\), require \(Nr\) to be a cube modulo \(q\).

For \(\gg_{N,M,R,r} X^{2/3}/(\log X)^C\) distinct primes \(p\le X\) with \(p\equiv r\bmod M\), there exist a **positive integer** \(z\) and a **positive integral pair** \(P\) on
\[
                    x^3+y^3=Np-z^3
\]
such that \([d]P\) is positive and both coordinates of \([d]P\) have exact denominator \(d\), simultaneously for **every** \(d\mid R\). The point \(P\) has infinite order. For each \(d\) the integer triple obtained from \(([d]P,z)\) by multiplication by \(d\) is primitive, even when \(N\) has cube factors. A division by the prime \(q\mid d\) gives \([d/q]P\), so all orders of deletion are possible. All coordinates of the original triples are bounded above and below by fixed positive multiples of \(p^{1/3}\).

In particular for **every** nonzero admissible integer \(n\), arbitrary modulus \(M\) and \(R\) prime to \(6nM\), choose \(N=|n|,\ r=r_3=1\), and negate the triples if \(n<0\). The levels \(np\equiv n\bmod M\) then carry all the indicated division chains. The primes are selected along with the chains. The deduction gives no division chain at the individual level \(n\).

One can prescribe any fixed number of disjoint collections of these marks on the same slice with the same \(P\), taking the indices in collection \(b\) to be \(bd\) for any distinct positive integers \(b\) prime to \(6R\). One can also prescribe arbitrary normalized real locations with a common third coordinate, at the cost of replacing the explicit indices by nested indices described below.

This is a paper proof. The [Lean file](Dec26Endpoint63Cofactors.lean) verifies the normalized form, the choices modulo nine, and transfer of exact denominator and primitivity data to every prime value. It does not prove the elliptic, approximation or analytic inputs. It extends the [prime cofactor multiplicity construction](multiple_prime_cofactors.md) using the formal-depth calculation from [division chains](Dec26Endpoint63Chains.md). Compare the [arbitrary denominator of a double on a total plane](prescribed_double_denominator.md) and [prime denominators for three times a prime](positive_integral_three_prime_levels.md).

## The common pair and its multiples

Fix the list of indices \(k=bd\), including \(b=1\). Choose one pair \(P^*=(x,y)\in\mathbb Q^2\) by approximation. We let \(c=x^3+y^3\) vary and specify open conditions at the following places. We shall later scale all pairs by \(L\), a positive integer with valuation one at each prime \(q\mid R\) and a unit at every prime dividing \(6NM\) outside \(R\). In the conditions below \(A=L^3c\).

* Over the reals take \(P^*\) near \((1,1)\), so all the finitely many selected multiples are positive since every index is odd.
* At every \(q\mid R\), take \(P^*\) of pole depth one with \(c\) a unit. For a chosen unit \(c_q\), the local point \((q^{-1},q^{-1}\sqrt[3]{q^3c_q-1})\) works by Hensel. Usually take \(c_q=1\). For \(q\mid(N,R)\), first choose a unit \(r_q\) agreeing with \(r\bmod q^{v_q(M)}\), and a unit \(w_q\) making
  \[
                 c_q=(N/q^3)r_q-w_q^3
  \]
  a unit. This is possible by testing \(w_q=\pm1\). Require \(c\) sufficiently close to \(c_q\), and \(L/q\) sufficiently close to one, so that
  \[
             (q w_q)^3+A\equiv Nr_q\bmod q^{v_q(N)+\max(1,v_q(M))}.
  \]
* For \(q\mid6NM\) outside \(R\), approximate either \(U=(0,1)\) on \(c=1\) or \(T=(1,1)\) on \(c=2\). These have order three and two respectively, and all chosen indices are prime to six. Consequently all selected multiples are integral in sufficiently small neighborhoods. We choose \(c=1\) locally except for two rules. At seven if \(7\mid M,\ 7\nmid N\), choose \(c=2\). At three write
  \[
               Nr_3\equiv \epsilon+C\delta\bmod9,\qquad
                    \epsilon,\delta\in\{1,-1\},\quad C\in\{1,2\}.
  \]
  Such a choice exists for all seven admissible residues. Choose \(c=C\) locally at three. Require \(A\equiv C\delta\bmod 9\) and, at each other prime in this bullet, \(A\) congruent to the local choice of \(c\) modulo the prime. These requirements only need \(c\) sufficiently close to its local choice and \(L\) close to one, except at three where \(L\equiv\delta\bmod9\).
* At an auxiliary prime \(\ell\nmid6NMR\), impose \(v_\ell(c)=1\) by approximating \((1,\ell-1)\). This makes \(A\) a noncube. At one more prime outside the list choose a pole of depth one with unit \(c\), ensuring nontorsion even if \(R=1\).

Continuity of the selected group operations follows locally by rescaling the curves by a cube root close to one. Approximate the finitely many local pairs simultaneously in two independent rational coordinates. At every \(q\mid R\) the pole depth at the chosen multiple \([k]P^*\) is \(1+v_q(k)\) by the [formal group calculation](Dec26Endpoint63Chains.md). Now choose \(L\) as indicated, with enough factors at all other primes to clear the remaining denominators of the finitely many multiples. CRT allows arbitrarily large \(L\). After scaling, \(P_0=LP^*\) is integral, \(A=L^3c\) is integral, and both coordinates of \([bd]P_0\) have denominator exactly \(d\). At each \(q\mid R\) both their numerators are units even when \(q\nmid d\).

## A primitive binary cubic with prime values

Choose a positive integer \(h\) so that, for each \(q\mid N\),
\[
            h^3+A\equiv Nr_q\bmod q^{v_q(N)+\max(1,v_q(M))}
\]
where \(r_q\) is any chosen \(q\)-adic unit agreeing with \(r\bmod q^{v_q(M)}\), using the choices already made above. For \(q\mid(N,R)\) take \(h\equiv qw_q\) to the required precision. For \(q\ne3\) outside \(R\) dividing \(N\), lift the unit root \(-1\bmod q\), since \(A\equiv1\bmod q\). If \(3\mid N\), the choices \(C,\epsilon,\delta\) give
\[
            Nr_3-A\equiv\epsilon\bmod 9 .
\]
Thus \(Nr_3-A\) is a cube of a unit at three as required. CRT supplies \(h\). In particular \(h\) is a unit at every \(q\mid N\) outside \(R\).

The integral binary cubic
\[
        F(t,s)=N^2t^3+3Nh t^2s+3h^2 t s^2+
               \frac{h^3+A}{N}s^3
\]
satisfies \(N F(t,s)=(Nt+hs)^3+A s^3\). Its first and last coefficients are coprime by the choices of \(h\). It is irreducible because \(A\) is a noncube. This avoids any fixed normalization after translation.

Prescribe local residues of \(t,s\) at primes of \(6NMR\), each making \(F\) a unit there and ensuring \(F\equiv r\bmod M\). Require \(s\) a unit at primes of \(NR\).

* At \(q\mid N\), take \(t=0,\ s=1\).
* For \(q\nmid N\) write \(z=Nt+hs\), now independently variable. At \(q\mid R\), take \(s=1\). Since \(q\mid A\), choose \(z=1\) if \(q\nmid M\), and otherwise lift a nonzero cube root of \(Nr\bmod q\) to solve \(z^3=Nr-A\) by Hensel.
* For the remaining primes dividing \(6M\), take \(s=1\) at three and solve \(z^3=Nr_3-A\) using its unit class modulo nine. Away from three, if \(q\nmid M\) take \(s=0,\ z=1\). For \(q\mid M,\ q\equiv2\bmod3\) use \(s=0,\ z^3=Nr\), since cubing permutes the nonzero residues and the root lifts. At seven with \(7\mid M\), every unit is a sum from \(\{0,\pm1\}\) and \(\{\pm2\}\), so there is a nonsingular solution of \(z^3+A s^3=Nr\bmod7\). For \(q\ge13\) dividing \(M\) Hasse's bound gives more than six points on the smooth cubic \(z^3+A s^3=Nr w^3\) modulo \(q\). At most three have \(w=0\), so a smooth affine point is available. Lift in a nonzero coordinate.

Choose a scalar lattice by CRT recording these residues to sufficient precision. Outside its modulus the test \(F(1,0)=N^2\) rules out fixed primes. The [Heath-Brown and Moroz theorem on translated cubics](https://doi.org/10.1112/S0024611503014497) now gives the claimed number of distinct prime values of \(F\) on a positive square, as in the [proof for three times a prime](Dec26Endpoint63Chains.md). We have \(s,t,z=Nt+hs\asymp p^{1/3}\). Scaling by \(s\) preserves every denominator. Take \(P=sP_0\) under the resulting curve isomorphism. If a prime divided every entry of the cleared triple for an index \(bd\), it would divide \(d^3Np\) to exponent at least three. At primes of \(R\) the two numerators are units. At primes of \(N\) outside \(R\), \(dz\) is a unit. No other prime can occur, proving primitivity. Distinct positive indices give distinct unordered pairs since equality up to a swap means equality up to sign in the group and \(P\) has infinite order.

## Independent control of the real positions

For any fixed finite list of collections, prescribe a positive point of \(x^3+y^3+z^3=1\) for each desired mark, with a common \(z=z_0\) across them. We can force the normalized locations to lie in any given neighborhoods, using indices \(k_{b,d}\) in place of \(bd\). Within each collection they satisfy \(k_{b,d}\mid k_{b,e}\) whenever \(d\mid e\).

Choose a real nontorsion point on \(E_1\). For each collection, order the divisors by increasing size and recursively set
\[
                  k_{b,d}=d\prod_{e\mid d}\lambda_{b,e}
\]
with each \(\lambda_{b,e}\equiv1\bmod 6R\) positive. On reaching \(d\), all factors except \(\lambda_{b,d}\) are fixed. Real density of multiples on arithmetic progressions allows \(\lambda_{b,d}\) to bring the resulting multiple as close as desired to the prescribed pair rescaled onto \(E_1\). We may avoid all previously chosen indices. Then impose all of these open conditions on the initial rational pair, normalizing each multiple by \(c^{1/3}\). The finite-place argument uses only coprimality to six and the valuations \(v_q(k_{b,d})=v_q(d)\) at primes of \(R\), which are unchanged. The integral base \(P_0\) can be retained by including index one separately without imposing positivity on the base.

Finally choose \(L\) large enough, then use the fixed congruences for \(h\) to approximate
\[
          \frac{N+h}{A^{1/3}}\ \approx\
                   \frac{z_0}{(1-z_0^3)^{1/3}} .
\]
The modulus for \(h\) is independent of \(L\), while \(A^{1/3}=Lc^{1/3}\) grows. The prime-producing square has \(t/s\to1\), hence \(z/(s A^{1/3})\) has limit \((N+h)/A^{1/3}\). Continuity gives the prescribed neighborhoods for all sufficiently large selected primes. The constants in the count can depend on the finite list and the neighborhoods.

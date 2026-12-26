# Reviewing the power saving and testing the prime factors at a fixed level

The [power-saving argument](Dec26PowerSaving.md) works at paper level with its stated rank inputs. One optional proof of the minor-arc bound needs a change, given below. I found no loss of a conductor multiplicity in the correction list. The claim about the exceptional set leaves open each prescribed level.

The [matrix criterion](#allowing-many-active-factors) below identifies which factors can occur in the quadratic norm of a least pair. It gives unconditional [rank upper bounds](#unconditional-rank-upper-bounds-and-exact-local-images), a cancellation counterexample and constructions in both sign classes. At each fixed admissible noncube, an almost-prime sieve supplies infinitely many [coordinates with a bounded list of square tests](#a-bounded-test-at-each-prescribed-level-without-a-prime-value-hypothesis). No argument forces one of these tests to pass. Separately, the [last section](#two-further-bounds-using-the-external-dedekind-erh) uses the external Dedekind ERH for a denominator-tail bound and a longer almost-all exclusion range.

There is a different way to interchange the quantifiers. **Fix any nonzero admissible integer \(n\).** For large \(Y\) there is a set \(\mathcal Z\) of \(N\gg_n Y\) distinct integers \(z\), \(Y<|z|\le2Y\), with everywhere locally integral slices of odd positive rank. Write \(t_z\) for the least positive common denominator of a rational pair on that slice. Both of the following hold.

1. There are absolute \(A,\sigma>0\). Take \((\log Y)^A\le Q\le Y\), and let \(1\le k\le(\log Y)/100\). For each \(j\le k\) prescribe **any** set \(U_j\) of at least \(Q^{1-\sigma}\) primes in \((Q,2Q]\). Except for a proportion \(O_n(Q^{-\sigma/2})\) of tuples \((q_1,\ldots,q_k)\in\prod_j U_j\), at least
   \[
                        N/(2\cdot4^k)
   \]
   coordinates in \(\mathcal Z\) satisfy \(\gcd(t_z,\prod_j q_j)=1\). The same statement holds for distinct primes, sampling uniformly among tuples with distinct entries. In particular there are \(\gg_{n,k}Y\) coordinates simultaneously avoiding any fixed number of typical primes in this range.
2. Let \(Q=(\log Y)^{a(Y)}\le Y\), where \(a(Y)\to\infty\) arbitrarily slowly. For all but \(o_n(Y)\) coordinates in \(\mathcal Z\),
   \[
                    \#\{q\le Q:q\text{ prime},\ q\mid t_z\}
                              =o_n(\pi(Q)).
   \]
   More quantitatively, for fixed \(\epsilon>0\) and \((\log Y)^{A(\epsilon)}\le Q\le Y\), at most \(\epsilon\pi(Q)\) primes divide \(t_z\) in this range up to \(Q\), except on \(O_{\epsilon,n}(Y^{1/4}\log Y)\) coordinates. The exceptional set may depend on \(Q\).

These are assertions about a **single actual least pair** at each \(z\). Both use the [external finiteness input](Dec26IntegerCoordinateBSD.md). Neither forces even one predetermined small prime to be absent. Adding the external Vojta theorem makes both statements uniform for \(0<|n|\le Y^3/2\) with \(N\gg Y/\log\log Y\). The arguments below are on paper.

## Checks on the power saving

Use the notation and equation numbers of [PowerSaving](Dec26PowerSaving.md).

* **Cubic tests.** For each underlying rational prime \(q\) the conductor divides \((27q^2)\) by the power basis and the conductor–discriminant formula. Products of characters use a common multiple of these ideals, also for the triangular change involving \(\ell\). With the norm lift of modulus \(k'\) this gives log norm at most \(2\log(3R)+4B+o(\log R)<10\log R\). The valuation at 3 of the radicand 3 in \(K\) is two. Thus the independent cubic classes include 3 in the prime case.
* **Folding.** Write \(\lambda\) for the quadratic character modulo 3. On units modulo \(k'\), \(3\mid k'\), the kernel of norm lifting is exactly \(\{1,\lambda\}\). Indeed split primes exhaust the unit classes congruent to 1 modulo 3 by Dirichlet, and unramified prime ideal norms belong to those classes away from the modulus. This argument on a common multiple works for primitive associates across moduli. A lift occurs at \(k'\) exactly when the chosen representative has conductor dividing \(k'\), since multiplying by \(\lambda\) preserves this divisibility. Both representatives agree at \(a'\), removing the half from the ideal sum. For \(\psi=\theta(\chi\circ N)\), ideal conjugation gives \(\psi/\psi^{\rm conj}=\theta^2\). This distinguishes every \(\theta\), and for \(\theta\ne1\) precludes a real character. **Count primitive characters with their own zeros.** Conjugating ideals can give the same \(L\)-function for distinct characters. Both contributions are needed and both are counted by the density estimate.
* **Zeros.** [Thorner–Zaman, Theorem 1.2](https://arxiv.org/pdf/1906.07717#page=3) includes degree one with no logarithmic prefactor. Finite-order characters here have bounded infinity type, so parameters \(O(R^{10}),2R^{100}\) give the asserted \(R^{Au}\). The nonreal case of [Kai, Theorem 2.3.1](https://arxiv.org/pdf/2209.11816#page=9) and [Landau–Page](https://arxiv.org/pdf/2003.02201#page=2) apply with \(c_0\) independent of small \(\kappa\). Use Page for primitive characters only. Simplicity also follows by taking the real logarithmic derivative of \(\zeta L(s,\xi)\) with a minus sign at \(s=1+c/\log R\). Its nonnegative coefficients give \(0\le 1/(s-1)-m/(s-\beta)+O(\log R)\) for multiplicity \(m\). Take \(c\) small and \(c_0\ll c\). Outside this one term, the geometric series in the note tends to zero as \(\kappa\) decreases. This would fail with an uncontrolled power of \(\log R\) multiplying the density bound.
* **Explicit formula.** The [completed logarithmic derivative](https://arxiv.org/pdf/1502.05679#page=7) yields the stated local estimates by subtraction at \(2+it\). Over \(\mathbb Q\) include also the odd Dirichlet gamma factor \(\Gamma((s+1)/2)\), with the same bound. The number of excluded strips of width \(O(H^{-2})\) for the shift is \(O(H\log X)\), so a line remains. In the crossed strip \(|\rho|\gg1+|\gamma|\), and even for short intervals subtracting the endpoint estimates suffices. In powers of \(X\) the costs before log factors are \(1-100\kappa,\,2/3+200\kappa,\,1-80\kappa\), all below \(1-70\kappa\). Endpoint rounding for retained terms costs \(O(R)\). There is no summation over all \(k'\) in one use of (3).
* **Model.** On \(j=a'+k'i\) average modulo \(df\) in \(i\). If \(f\nmid k'\), a deficient prime power of \(f\) gives zero by primitivity, including the case of no unit lift. Otherwise the \(d\)-part survives only for \(d\mid\operatorname{rad}(k')\), all within \(Y\). Its Euler factors give exactly \(k'/\varphi(k')\) on units after normalization and zero off units. Here \(Y=X^{1/10}\) as in that proof. On the polynomial progression the analogous average has absolute character factor \(\le L_f\) since the local unit proportions are \((1-1/q)(1+A_q)\). The total boundary cost in (8) is at most \(X^{1/5+102\kappa+o(1)}\). For a Page character with \(f\mid M\), squarefreeness at odd primes implies \(f\mid M/h\), including \(h=\ell\). A large odd factor permits either quadratic sign with a positive proportion of the local choices. Otherwise the Weil estimate applies at an odd factor \(>B\) outside \(M\).
* **Inverse.** For fixed \(M,s\) the moment is over unrestricted \(n\), prior to choosing any \(r\) or excluding \(\ell\mid n\). This is important for the zero average of a singleton prime. The upper bound \(2q^{1/4}/(q-1)<1\) holds for \(q\ge7\), and outside \(M\) surviving total exponents start at two. The incomplete periods cost \(X^{-2/5+o(1)}\). The complete contribution \(X^{-1/20+o(1)}\) gives \(X^{0.97+\kappa+o(1)}\) exceptions at the chosen threshold. The real square in (6) then gives positivity as claimed.
* **Minor arcs.** The named cubic Weyl bound is sufficient. The literal Cauchy–Schwarz estimate in [Image63Frequency](Dec26Image63Frequency.md) gives exponent \(1/8\) on the bracket and by itself falls short of \(R^{-1/10}\). Instead use \(\tau(j)\le T^{o(1)}\) after the two differences. Spacing in blocks of length \(\lfloor d/2\rfloor\) bounds the sum of the unsquared minima by \(O((1+T^2/d)(T+d\log(2d)))\). This gives exponent \(1/4\), hence the required saving. For \(d\le R^{1/2}\) the approximating denominator after division is \(\le6K_0d<R\) and the error is \(O(hR^{1/2}/X)<R/X\). Parseval, the threshold \(T R^{-o(1)}\) and the union over \(R^{2/1000}\) choices leave room for \(\eta=\kappa/8\).

[Dasgupta–Voight, Theorem 1.2.1](https://arxiv.org/pdf/1707.05874#page=1) covers exactly the needed prime case. For \(\ell p\equiv8\bmod9\) the inert count and the indicator for \(\pm1\bmod9\) are both one. The root number is \(-1\) by [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13). With the rational three-isogeny, [Česnavičius, Corollary 1.5](https://arxiv.org/pdf/1207.0431#page=2) requires only finiteness of the 3-primary part. I use the [cited external statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean#L113) as given, without an independent verification of that development.

Simply increasing \(X\) at a fixed level cannot force the prime construction. For example \(n=3u^3\), \(3\nmid u\), is admissible. Every sufficiently large prime \(p=sn+v^3\) has 3 a cube modulo \(p\), contradicting a required test. This obstructs the method even on represented levels.

## Allowing many active factors

The [descent matrix of Elkies and Rogers, §3](https://arxiv.org/pdf/math/0403116#page=5), based on Selmer's descent, controls cancellation of the signs in [the prime tests](Dec26Image63Frequency.md). Use \(K=\mathbb Q(\omega)\), with \(\omega\) a primitive cube root of unity. Take any positive odd squarefree \(D>2\) prime to 3 in either row of the table. Let \(s\) be the number of split primes dividing it, and \(m\) its total number of prime factors. Choose cubic characters \(\chi_p=\omega^{c_p}\) at the split primes \(p\mid D\), with \(c_p\) valued in \(\mathbb F_3\). Define an \(s\times m\) matrix over \(\mathbb F_3\) by
\[
       A_{p,r}=c_p(r)\quad(r\ne p),\qquad
       A_{p,p}=-\sum_{r\mid D,\ r\ne p}c_p(r),
\]
where column labels are primes. Put \(E(q)=(q^2-1)/3\bmod3\) for \(q\ne3\), and write \(E_D=(E(r))_{r\mid D}\).

**Suppose \(\operatorname{rank}A=m-1\)** and a rational pair exists. For a least pair with denominator \(t\), use these parameters.

| \(D\bmod9\) | Inert prime factors | \(j\) | \(a\in\mathbb F_3^s\) |
|---|---|---|---|
| 7 | none | 0 | either generator of \(\ker A^t\) |
| 8 | one | 1 | unique solution of \(A^t a=-E_D\) |

For \(q\nmid3D\) prime with \(D\) a cube modulo \(q\),
\[
         q\mid t\quad\Longrightarrow\quad
                  \sum_p a_p c_p(q)+j E(q)=0.
\]
This is an equivalence at two. In row one \(9\mid t\) implies \(\sum_p a_p c_p(3)=0\), and in row two \(3\nmid t\). These implications use no analytic input. They include (1a) of Image63Frequency with the sign fixed by the inert column. In that case the rank condition is precisely the noncube condition on the inert factor. The statements do not impose a bound on \(m\).

To prove them, write \(x^3+y^3=Dt^3\) with coprime integer numerators \(x,y\). Use the two primary charts of [Image63Frequency](Dec26Image63Frequency.md), in the notation of [the correction at shared primes](Dec26Shared.lean). If \(3\nmid t\), set \(L=x+y,\ T=-y+(x-y)\omega\). In row one use \(C=T,\ j=0\), and in row two exchange the pair so \(3\mid y\) and use \(C=x+y\omega,\ j=1\). If \(3\mid t\), in either row use \(u=(x+y)/3,\ L=9u,\ C=T=x-u+u\omega,\ j=0\). Thus \(T=\omega^j C\), and
\[
        L N(C)=Dt^3,\qquad N(C)=D_1 w^3,\qquad L=D_0 h^3,
                      \qquad D_0D_1=D,\quad t=hw .
\]
The two factors are coprime, and \(D_1\) consists of split primes. Factor the primary \(C\) as a cube times one of \(J_p=J(\chi_p,\chi_p),\overline J_p\) for each \(p\mid D_1\). This follows by the same Jacobi factorization prime by prime. Set \(a_p=1,-1,0\) for these two choices and absence, respectively. At an inactive \(r\mid D_0\), the square \(T^2\) is scalar modulo \(r\). Applying the onefold or twofold Frobenius rule gives \(\sum_p a_p c_p(r)=-j E(r)\). The same calculation applies to \(q\mid t\) with \(q\nmid3D\) and \(q\mid L\). For \(q\mid N(C)\) outside \(3D\), take a reduction with \(T\ne0\). There \(T\) is a cube times \(D_0\), by \(T+\bar T=-L\) or \(T-\bar T=u\sqrt{-3}\). Hence \(D_1 T\) is a cube when \(D\) is, giving the stated test by the onefold rule after removing the cube factor. At two the test is exact since it detects \(T\bmod2=1\) in \(\mathbb F_4\), equivalent to even \(L\). The rule at three follows from [the supplementary law](Dec26Image63Supplement.lean) by multiplying the normalized second-coefficient rules modulo nine.

For an active \(p\mid D_1\), put \(e=(p-1)/3\). Choose \(f\) with \(f(\chi_p(x)^{a_p})=x^{-e}\) on units. For the corresponding generator \(J_p^*\),
\[
          f(J_p^*)=-(-1)^e{2e\choose e}=(e!)^{-3}.
\]
Indeed the only surviving term in \(\sum_x x^{2e}(1-x)^{2e}\) has degree \(3e\), and then use Wilson's theorem. Primitivity gives \(f(T)\ne0\), a cube times \(D_0\) as before. Multiplying the onefold identities at all other active factors gives
\[
       f\left(\prod_{r\ne p}\chi_r(p)^{a_r}\right)
          =f(\omega)^{je}(D/p)^{-e}
          =f(\omega)^{je} f(\chi_p(D/p)^{a_p}).
\]
Here and below products of characters run over split indices. Since \(e=-E(p)\) modulo 3, all columns together give \(A^t a=-jE_D\). This part applies to **every** pair.

It remains to rule out \(j=0,\ a=0\) for a least pair. In that case \(C=(R+S\omega)^3\), with \((R,S)=1,\ 3\nmid R+S\). If \(3\nmid t\), the three numbers \(2R-S,2S-R,R+S\) have the first two summing to the last and product \(D h^3\) by the trace. They are pairwise coprime. If \(3\mid t\), use \(S,R-S,R\) instead, with product \(u/3=D(h/3)^3\), by the second coefficient. Assign labels \(0,1,2\) to the three factors. Each prime of \(D\) inherits the label of its factor. Reducing the addition relation modulo a split \(p\mid D\) says the ratio of the other two factors is a sign modulo \(p\). The label differences from the owner are opposite in \(\mathbb F_3\), so the label vector lies in \(\ker A\). It is constant by hypothesis. Thus one factor is \(D\) times a cube and the other two are cubes. The cube base in that factor has absolute value dividing \(h\), or \(h/3\) in the second case. The same addition relation yields a rational pair on level \(D\) with denominator at most \(h\) in the first case or \(h/3\) in the second. In the first case \(w=N(R+S\omega)>1\), since a unit cube would give \(x=y=\pm1\). This contradicts minimality. In row two \(A^t\) is injective, so \(j=0\) is impossible, and all the conclusions follow.

### Unconditional rank upper bounds and exact local images

The [Elkies–Rogers bound](https://arxiv.org/pdf/math/0403116#page=5) takes the following form. I give the descent calculation to identify the actual numerator classes and their local consequences. Here \(D>2\) is odd, squarefree, and \(7\) or \(8\bmod9\), with **any** number of inert factors. For class 7 put \(r=\operatorname{rank}A\). For class 8 take \(r\) to be the rank after appending \(E_D^t\) as one row. Then
\[
       \operatorname{rank}_{\mathbb Z} E_D^{\rm Fermat}(\mathbb Q)
       \le
       \begin{cases}
         m+s-2r-1,&D\equiv7\bmod9,\\
         m+s-2r,&D\equiv8\bmod9 .
       \end{cases}
\]
These bounds require **no finiteness of Tate–Shafarevich groups and no rank parity input**. In particular the two full-rank rows in the table have rank at most one, and rank exactly one whenever a rational pair exists.

Here are the arithmetic inputs and the descent. Write \(E:x^3+y^3=D,\ O=[1:-1:0]\), \(E':Y(Y+D)=X^3\), and \(\phi(x,y)=(-xy,-x^3)\). This is the [Euler three-isogeny described by Elkies, p. 7](https://people.math.harvard.edu/~elkies/euler_14t.pdf#page=7), in Weierstrass coordinates on the target. Directly the identity gives the map, it has degree three by extraction of a cube root and it takes the three boundary flexes to infinity. Use the standard [isogeny facts](https://math.mit.edu/classes/18.782/2023sp/LectureNotes24.pdf) and [duality](https://webusers.imj-prg.fr/~marco.maculan/files/2021/elliptic_curves/02122020.pdf#page=3). The dual \(\psi:E'\to E\) has \(\psi\phi=\phi\psi=[3]\) on the respective curves. Its kernel is generated by \(U=(0,0)\) since \(U\) is the image of a flex with \(x=0\). There is no nonidentity rational torsion on \(E\). At good primes \(p\equiv2\bmod3\) its order of reduction is \(p+1\) by bijective cubing. By [prime-to-residue-characteristic torsion injection](https://math.berkeley.edu/~ltomczak/notes/Lent2023/EC_Notes.pdf#page=30) and Dirichlet's theorem, rational torsion has order dividing 6. The nonzero 2-torsion has \(x=y,\ x^3=D/2\), and the 3-torsion consists of the nine flexes, with one homogeneous coordinate zero. None other than \(O\) is rational.

**The quotient on \(E'\).** For an ordinary point with \(Y\ne0\), take the cube class of \(-Y\). At \(U\) take \(D^{-1}\), and at infinity take 1. These are the [Kummer classes](https://math.berkeley.edu/~ltomczak/notes/Lent2023/EC_Notes.pdf#page=48) of the \(\phi\)-fibers over \(K=\mathbb Q(\omega)\). Indeed \(x^3=-Y,\ y=-X/x\), and \((x,y)\mapsto(\omega x,\omega^2 y)\) is a deck transformation, necessarily translation by a fixed kernel element. At \(U\) use \(y^3=D\) and the inverse action on \(y\). Equal classes imply that the points differ by \(\phi E(K)\), since their lifts have identical Galois translation cocycles. For rational points this already gives equality modulo \(\phi E(\mathbb Q)\), by adding the conjugate lift and using that the quotient is killed by 3. Rational cube classes inject into those of \(K\) by the norm.

Only primes of \(D\) contribute to these classes. Indeed outside \(D\), comparing valuations in \(Y(Y+D)=X^3\) gives \(3\mid v_p(Y)\). Write \(b_p=v_p(Y)\bmod3\) at \(p\mid D\). For split \(p\mid D\) the unit part of \(Y/D^{b_p}\) is a cube modulo \(p\). If \(v_p(Y)\le0\), \(Y+D\) has the same leading unit as \(Y\). If \(v_p(Y)=1\), then \(Y/D\equiv-1\bmod p\). If \(v_p(Y)>1\), then \(Y+D\) has the leading unit of \(D\) and \(b_p=2\). This gives \(Ab=0\). For \(D\equiv8\bmod9\) the 3-adic unit part of \(Y\) must be \(\pm1\bmod9\). For negative valuation compare the two units after scaling, using \(3\mid v_3(Y)\). For positive valuation \(Y+D\equiv-1\bmod9\), and for unit \(Y\) with \(3\mid Y+D\) we have \(Y\equiv1\bmod9\). Two units are impossible since \(Y\equiv2\bmod3\) would give \(Y(Y+D)\equiv2\bmod9\). Thus \(E_D^t b=0\) by additivity of \(E\) on 3-adic units. The exceptional point classes satisfy the same tests. Hence \([E'(\mathbb Q):\phi E(\mathbb Q)]\le3^{m-r}\).

**The quotient on \(E\).** Put \(T_0=\omega x+\omega^2 y,\ F=-T_0/\bar T_0\), where the bar conjugates coefficients. Then \(F(O)=1\), and \(\operatorname{div}F=3[P_1]-3[P_2]\) at the two nonrational boundary flexes. The divisor \(\psi^*([P_1]-[P_2])\) is principal. Indeed for lifts \(R_i\) of these flexes, the difference of the two fiber sums is \(3(R_1-R_2)=\phi(P_1-P_2)=0\) in \(E'\). Use the elliptic curve identification with \(\operatorname{Pic}^0\). A function with this divisor normalized to value 1 at infinity is defined over \(K\) by uniqueness and has cube \(F\circ\psi\). Under translation by \(U\) it transforms by a nontrivial cube root of unity, since otherwise \(F\) would be a cube and \([P_1]-[P_2]\) principal. Thus the class of \(F\) determines the \(\psi\)-fiber cocycle, and again equality of classes implies equality modulo \(\psi E'(\mathbb Q)\).

This class is precisely \(\omega^{2j}C/\bar C\) modulo cubes. For the second primary chart \(T_0=\sqrt{-3}\,C\) on the integer numerators. Exchanging the pair inverts the class, so allow \(j=-1\) and the negated vector in class 8. Hence the class is determined by \((a,j)\), and conversely the valuations at the two primes over each split factor recover \(a\), after which \(j\) is recovered since \(\omega\) is not a cube in \(K\). The equation \(A^t a=-jE_D\) bounds \([E(\mathbb Q):\psi E'(\mathbb Q)]\) by \(3^{s-r}\) in class 7 and \(3^{s+1-r}\) in class 8, counting infinity as zero.

Multiply the two index bounds and divide by three, since \(U\notin\phi E(\mathbb Q)\) and
\[
     [\psi E'(\mathbb Q):3E(\mathbb Q)]
       =[E'(\mathbb Q):\phi E(\mathbb Q)+\langle U\rangle].
\]
[Mordell–Weil](https://math.berkeley.edu/~ltomczak/notes/Lent2023/EC_Notes.pdf#page=36) and absence of rational 3-torsion give the stated bounds.

In either full-rank row of the table, \(\psi E'(\mathbb Q)=3E(\mathbb Q)\). Thus a pair has \(a=j=0\) exactly on this subgroup. **All pairs outside \(3E(\mathbb Q)\)** obey the same tests as a least pair. In row two, \(3\mid t\) for a pair exactly when its point belongs to \(3E(\mathbb Q)\). In both rows if the test at two excludes 2 for a least pair, then the same subgroup describes precisely the even denominators. Otherwise every pair has even denominator.

There is a complementary negative case in row two. If \(E_D^t\) is outside the row space of \(A\), then \(j=0\) for every solution of the transpose equation. Every pair on this \(D\) must therefore have a factor of 3 in its denominator. With exactly one inert factor and \(\operatorname{rank}A=m-2\), the augmented rank is then \(m-1\), and the rank upper bound is still one. More generally, in class 7 the test column \((c_p(2))_p\in\operatorname{im}A\) forces every denominator even. In class 8 the same holds for the column with \(E(2)\) appended when it is in the image of the augmented matrix. Both statements are direct orthogonality to the corresponding kernels.

Finally, whenever the rank is one, a generator gives a least pair whose denominator divides every other denominator on the slice. Indeed, as in [the exact denominator argument](Dec26DescentSparseCoordinate.md), pole order \(j>0\) of the pair at a prime means \(v_p(X)=-2j,\ v_p(Y)=-3j\) on \(E'\). The [integral formal group](https://math.berkeley.edu/~ltomczak/notes/Lent2023/EC_Notes.pdf#page=22) on this model has parameter \(-X/Y\) of valuation \(j\), and integer multiplication preserves depth at least \(j\). Hence any additional local integrality condition achieved by any pair on a rank-one slice holds for a generator. This allows separate prime tests to be combined on that same pair.

**The same upper bounds hold for \(\dim_{\mathbb F_3}\operatorname{Sel}_3(E/\mathbb Q)\).** Here is a check of the local form of [Elkies–Rogers, §3](https://arxiv.org/pdf/math/0403116#page=5) in these conventions. For \(\phi\) we have \(E[\phi]\simeq\mu_3\), by the deck action above. The Kummer test on \(Y\) is local, so the same bound \(m-r\) on dimension holds for \(\operatorname{Sel}_\phi(E)\). For \(\psi\) the kernel is constant of order three. Restriction to \(K\) is injective by the coprime degree, giving Kummer classes inverted by conjugation. At good primes away from 3 they are unramified by étaleness of the division fibers. Hence their valuations there are multiples of three. Unique factorization in \(\mathbb Z[\omega]\) and the opposite valuations modulo three at conjugate primes then give representatives
\[
                   \omega^{2j}\prod_p(J_p/\bar J_p)^{a_p}.
\]
In particular the primes fixed by conjugation, including the ramified one at three, have valuation zero modulo three.

Locally compare this expression with \(F\) on an affine point, avoiding the finite boundary since isogeny images are open in the local group. In class 7 the calculation with \(C\) at three still gives \(F\equiv\pm1\bmod3\) in \(\mathcal O_{K_3}\). The \(J_p\)'s are primary and all local unit cubes are \(\pm1\bmod3\), forcing \(j=0\). For \(p\mid D\) clear denominators locally to primitive integral coordinates. If \(p\) is inert then \(p\mid x+y\) and \(F\equiv1\bmod p\), giving the same transpose equation by twofold Frobenius. At split \(p\) with \(a_p=0\) the valuation of \(F\) is zero modulo three, again forcing \(p\mid x+y\) and \(F\equiv1\bmod p\). At split \(p\) with \(a_p\ne0\) choose the embedding making \(J_p^*\) a unit as above. The valuation of \(F\) is \(-1\bmod3\), so \(T_0\) is a unit and reduces to \(-(x+y)\). Thus \(F=-T_0^2(x+y)/(Dt^3)\) has local cube class \(1/D\), whereas \(J_p^*/\bar J_p^*\) has class \(1/p\). In either split case apply the residue power \((p-1)/3\) to the remaining units. Each \(J_q/\bar J_q\) for \(q\ne p\) gives \(\chi_q(p)\) by onefold Frobenius, since \(J_q/\bar J_q=(qJ_q)^{-1}J_q^3\). This yields \(A^t a=-jE_D\) as claimed.

Finally use the Kummer exact sequence for the composite isogeny
\[
  0\longrightarrow \langle U\rangle\longrightarrow
  \operatorname{Sel}_{\phi}(E)\longrightarrow\operatorname{Sel}_3(E)
     \longrightarrow\operatorname{Sel}_{\psi}(E').
\]
Here exactness is asserted through the middle groups. It follows from \(0\to E[\phi]\to E[3]\to E'[\psi]\to0\) and the local Kummer diagrams. In particular a lift of a class mapping to zero still obeys the local \(\phi\)-condition, since its image in \(H^1(\mathbb Q_v,E)\) equals that of the original 3-Selmer class. See also [the isogeny Selmer conventions and Kummer sequences](https://arxiv.org/pdf/2611.29541#page=3). The dimension bounds now follow.

For the two full-rank rows, the 3-Selmer dimension and the \(3^\infty\)-Selmer corank are therefore both **exactly one**. The lower bound is [Kezuka's root number](https://arxiv.org/pdf/2110.05521#page=13) and [3-isogeny parity, Česnavičius, Theorems 1.3–1.4](https://arxiv.org/pdf/1207.0431#page=2), using \(E(\mathbb Q)[3]=0\). Ordinary rank one and vanishing of \(\operatorname{Sha}(E/\mathbb Q)[3]\) follow if there is a pair, in particular under the external finiteness input stated above.

### Noncubes at every factor can still cancel

Take
\[
          D=1366891=37\cdot36943=(679/2)^3+(-671/2)^3 .
\]
It is \(7\bmod9,\ 1\bmod7\), and both factors are active in the displayed pair. Both are prime by trial division through 192. Here is the table of \(q^{(p-1)/3}\bmod p\), with \(r\) the other factor.

| \(p\) | \(q=2\) | 3 | 5 | 7 | \(r\) |
|---|---:|---:|---:|---:|---:|
| 37 | 26 | 10 | 10 | 10 | 26 |
| 36943 | 13600 | 23342 | 23342 | 13600 | 23342 |

Thus 2, 3, 5 and 7 are all noncubes at **both** factors. Yet \(c_{37}(2)=c_{37}(36943)\), while \(c_{36943}(2)=-c_{36943}(37)\). The column at two is orthogonal to the entire kernel of \(A^t\). Consequently **every rational pair has even denominator**. This example lies on the admissible hard level \(D-1\) with integer coordinate \(-1\). It blocks the proposed extension based solely on noncubeness at all active factors. The matrix criterion still requires control of the mutual cubic symbols of the prime factors of \(\sigma n+v^3\) at a fixed \(n\).

### A construction with every split factor active

Here is a positive counterpart for any \(s\ge2\). In row one prescribe a directed cycle \(p_1\to p_2\to\cdots\to p_s\to p_1\). In row two prescribe a path \(p_1\to\cdots\to p_s\to\ell\), with \(\ell\) inert. Give the arrows weight 1 and every other off-diagonal entry weight zero. Take \(p_1\equiv7\bmod9,\ p_i\equiv1\bmod9\) for \(i>1\), and \(\ell\equiv5\bmod9\) if present. The kernel of \(A\) consists of constants. In both rows take \(a=\mathbf 1\), since \(A^t\mathbf1\) is zero in the cycle and is \(-1\) at \(p_1\), \(1\) at \(\ell\) and zero elsewhere in the path. Thus every split factor is active on **every least pair**.

Prescribe any finite set of primes \(\mathcal Q\) containing 2, 3 and 7. Outside the factor primes, one can require **every** \(q\in\mathcal Q\setminus\{3\}\) to be a noncube at **every** split factor and absent from the least denominator. In row two 3 itself is absent. In row one require 3 also to be a noncube at every factor and exclude \(9\mid t\). To see this, assign \(c_{p_i}(q)=1\) for \(i<s\) and choose the last value in \(\{\pm1\}\) to make \(\sum_i c_{p_i}(q)+jE(q)\ne0\). Use the same rule with zero shift for \(q=3\) in row one. Require every factor to be \(1\bmod q\) at tested split \(q\), so the local cube tests apply.

Choose \(\ell\) first if present, then \(p_i\) in order, all distinct and outside \(\mathcal Q\). The conditions at earlier split factors prescribe ordinary unit classes for the next prime. The conditions *from* a new split factor at earlier primes, at \(\ell\) and at the tested primes are independent cubic Kummer conditions over \(K\). Indeed these rational prime classes are independent by valuations. Their Kummer compositum over \(K\) intersects the cyclotomic extension realizing the ordinary congruences just in \(K\). Conjugation acts by inversion on the Kummer group and trivially on the cyclotomic group. Hence Chebotarev supplies degree-one prime ideals with all these choices, using the cubic character determined by the choice of ideal. Degree-two primes are negligible. With all but the last factor fixed this gives \(\gg_{s,\mathcal Q}X/\log X\) different \(D\le X\). The root sign is negative and the local tests hold, so the external rank input gives rational pairs. Taking \(n=D-1,\ z=-1\) gives admissible levels. Here the level varies.

For a finite positive check in row one, \(445327=97\cdot4591=(694/11)^3+(637/11)^3\). The two primes are mutual noncubes. Their power rows on \(2,3,5,7\) are \((35,35,35,35)\) and \((4280,4280,1,1)\), with values 61 and 310 on the other factor. Thus the matrix excludes \(2,5,7\) and \(9\mid t\). The only candidates below 11 are 1 and 3. Both factors are active, so the numerator sum for \(t=1,3\) must be 1 or 9 respectively, since the norm absorbs a cube supported only on split primes. The required squared differences are \(593769\) and \(1781281\), neither square. Thus the minimum is 11.

### What can be imposed before the last prime at a fixed level

Fix an admissible noncube \(n\). Use the cycle for \(n\equiv\pm3\bmod9\), the path otherwise. Choose \(\sigma=\pm1\) and a class of \(v\bmod9\) giving \(D=\sigma n+v^3\equiv7\) or \(8\bmod9\) respectively, with \(z=-\sigma v\). Enlarge \(\mathcal Q\) by the prime divisors of \(n\). Take \(s\ge 2,\ s\equiv1\bmod3\). For all \(p_i\) coprime to \(n\) impose the **same** character vector \(c_{p_i}(q)=b_q\) on \(\mathcal Q\). Necessarily
\[
                 \sum_{q\mid n}v_q(|n|)\,b_q=0\quad\text{in }\mathbb F_3,        \tag{*}
\]
since \(\sigma n\equiv-v^3\bmod p_i\). The desired tests are \(b_q+jE(q)\ne0\) at tested \(q\ne3\), with \(b_3\ne0\) in the cycle and no condition on \(b_3\) in the path. At seven the exclusion is used only for \(n\not\equiv\pm3\bmod7\).

Even imposing the linear test at seven, these demands and (*) are compatible apart from the following two cases.

* In the cycle, if \(n=3u^3\) for an integer \(u\), then \(b_3=0\) is forced, losing the test at 9.
* In the path, if the cube class of \(n\) is supported on one prime \(q\ne3\) with \(q\equiv\pm1\bmod9\), then \(b_q=0\) is forced and \(E(q)=0\).

Indeed transform variables to \(b_q+jE(q)\) away from three. In the cycle use \(b_3\) unchanged. Two nonzero variables with nonzero coefficients can realize any sum in \(\mathbb F_3\). In the path a coefficient at three can instead be solved for freely when nonzero. With one supported prime only, the exceptions are exactly the vanishing shifts just listed, using admissibility in the cycle. Dropping the conflicting test always leaves choices. Some \(b_q\) may be zero in the path, where the shift itself can suffice. These exceptions concern only the test. Existence of an integral triple remains a separate question.

Choose the auxiliary factors \(\ell\) if needed and \(p_1,\ldots,p_{s-1}\) as above, now with the vector \(b\), and let \(H\) be their product. By (*) there is a simple root of \(D\) modulo each factor \(r\mid H\), also at the inert prime. Lifting modulo \(r^2\) prescribes \(D/H\bmod r\) to be any specified unit, so enforce each entry \(c_{p_i}(p_s)\). At the tested \(q\ne3\), require \(D\) to be a nonzero cube, except for the special class at seven, where use \(\pm2\). This is possible by [coordinate selection](Dec26Image63Frequency.md). CRT gives \(v=v_0+Mk\) with \(M=9H^2\prod_{q\in\mathcal Q,\ q\ne3}q\).

What remains is **one prime value**
\[
                      p_s=\big(\sigma n+(v_0+Mk)^3\big)/H
\]
with the specified outgoing cubic character vector, including the last arrow. The polynomial is irreducible over \(\mathbb Q\). It has no fixed prime divisor, since at primes of \(M\) it is a unit throughout, and outside \(M\) it has at most three roots. The prime needs to avoid the finite set \(\mathcal Q\) and earlier factors. Chebotarev for unrestricted primes does not prove this prime-value assertion. Nor does the transfer over almost all levels. No sufficiency of the visible compatibility conditions for this step is assumed.

### An exact integral test and a restriction on taking large coordinates

Let \(B\) be the product of the inactive factors, recovered from the zero entries of \(a\) and the inert factor if present, under the rank hypothesis on \(A\). For any \(D\) as in the matrix theorem admitting a pair,
\[
       t=1 \quad\Longleftrightarrow\quad
                  (4D/B-B^2)/3 \ \text{is an integer square}.
\]
In fact an integral pair is minimal and has \(x+y=B\), so the square is \((x-y)^2\). Conversely the square root is odd by reduction modulo four, giving the pair by halving its sum and difference. Thus \(B=1\) in the cycle and \(B=\ell\) in the path. For fixed \(n,B\), substituting \(D=\sigma n+v^3\) gives a nonsingular elliptic curve in the difference and \(v\), since \(4\sigma n\ne B^3\) by oddness. [Siegel's theorem](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=293) gives only finitely many integral \(v\) passing this test.

There is a stronger obstruction using the [external integer \(abc\) input](Dec26Global63Uniform.md#external-inputs-and-scope). For fixed \(n\) along the cycles or paths just constructed, with \(\ell\nmid n\) but allowing \(\ell\) to vary,
\[
                   t\gg_{n,\varepsilon}|v|^{1/12-\varepsilon} B^{-7/12}.
\]
Indeed \(t=hw\) as above. For \(3\nmid t\), \(x+y=B h^3\) gives
\[
             4(vw)^3+(4\sigma n w^3-B^3 h^6)=3B(x-y)^2.
\]
For \(3\mid t\) use \(x+y=B h^3/3\), multiplying the coefficients 4 and \(3B\) in this display by 27 and 9 respectively. The parenthesized term \(C\) never vanishes in the cycle, since \(v_3(n)=1\) and the two terms have different valuations modulo three. In the path the inert \(\ell\) divides neither \(n\) nor \(w\), so again \(C\ne0\). Consequently, even without \(abc\), fixing \(n,B\) and bounding \(t\) leaves only finitely many \(v\) by applying Siegel to the finitely many choices of \(h,w\). Also \(x\ne y\) by squarefreeness and \(D>2\). The last right side has absolute value \(\ll_n(|v|w)^3\) on these positive slices for large \(v\). Apply \(abc\) after dividing out the common gcd \(g\), using \(g\operatorname{rad}(C/g)\le |C|\). This gives
\[
    (|v|w)^3\ll_{n,\delta}
               \big((|v|w)^{5/2}\sqrt B\,|C|\big)^{1+\delta}.
\]
Since \(|C|\ll_n B^3 t^6\), small enough \(\delta\) proves the bound. Even a successful prime-value construction with a growing test set would leave this height issue. On the path, integral success at unbounded \(v\) would require at least \(B\gg_{n,\varepsilon}|v|^{1/7-\varepsilon}\). For \(t=1\) this last bound on \(B\) applies to **any** squarefree slice here, without the matrix rank condition, since \(C=4\sigma n-B^3\ne0\) by oddness.

### A bounded test at each prescribed level, without a prime-value hypothesis

Keep \(n,H,M\) and the progression above fixed. By [Booker–Browning, Theorem 1.1 and Table 1](https://arxiv.org/pdf/1511.00601#page=2) for this irreducible cubic, there are \(\gg_{n,M}Y/\log Y\) distinct \(0<v\le Y\) with \(R=(\sigma n+v^3)/H\) positive squarefree having at most four prime factors. It is prime to \(H\). Each such \(D=HR\) still has the required local pairs and root sign, since squarefreeness fixes the parity of the number of inert primes from \(D\bmod3\). Positive rank again uses external finiteness. The following **integer test** is independent of that rank input.

Form the actual matrix \(A\) for \(D\), allowing any number of inert factors. The derivation of \(A^t a=-jE_D\) used no restriction on that number. To test for an integral pair take \(j=0\) in the cycle construction, \(j=1\) in the path construction. On the known split primes \(p_1,\ldots,p_{s-1}\) the square block of \(A\) is upper triangular with diagonal \(-1\). Indeed the sum of the off-diagonal entries from \(p_i\) to the new factors equals \(c_{p_i}(R)\), fixed by the lift, and is 1 precisely at the last known split prime. Hence assigning the \(u\le4\) new split entries of \(a\) determines every remaining entry by the equations of \(A^t a=-jE_D\) at the known split primes. Discard inconsistent assignments. For each remaining assignment form \(B\) from its zero entries and all inert factors as before, and test the square condition. This is necessary and sufficient, since passing a square test itself constructs a pair.

For all sufficiently large \(v\), the new factors cannot all be inactive, since then \(B\ge R\gg_H D\) while \(B^3\le4D\) is necessary. They cannot all be active either, since that would give \(B\mid H\) and only finitely many \(v\) by the fixed-\(B\) elliptic curve argument. Thus both kinds of new factor are required. If \(u=4\) there are four new split primes. Complementary supports on these primes cannot both occur, since the two candidate \(B\)'s would have product at least \(R\), exceeding \((4D)^{2/3}\) for large \(v\). For complementary supports of sizes one and three, at most \(2^3\) sign choices remain per complementary pair. For size two at most \(2^2\) remain. This gives at most \(4\cdot8+3\cdot4=44\) tests. If \(u\le3\) there are at most 27 even before these two deletions. On the cycle, opposite vectors give the same \(B\), reducing the bound to 22. The simpler 81-test bound needs no finite exceptions. The number of prescribed split primes in \(H\) is unrestricted. These are tests on infinitely many integer coordinates at each level. No argument forces one of the squares.

The **3-Selmer dimension and rank are both at most seven** on all these slices, regardless of the number of prescribed factors. Put \(d=s-1\) for the number of known split factors in the construction, and \(k=\omega(R)\le4\). In the cycle the matrix has \(d+u\) rows, \(d+k\) columns and rank at least \(d\). In the path it has one extra column at \(\ell\), zero in the \(d\) known rows. Since \(E(\ell)=2\), the augmented rank is at least \(d+1\). Thus either rank bound above gives \(k+u-1\le7\). This upper bound uses only the two explicit descents.

**If no auxiliary factors are desired, seven or four square tests suffice.** Take \(H=1\) and impose just the local conditions on \(D=\sigma n+v^3\) at the tested primes and modulo nine. The same irreducibility and no-fixed-prime-divisor argument gives \(\gg_{n,M}Y/\log Y\) squarefree values with at most four prime factors by Booker–Browning. In class 7 the dimension bound is at most seven. In class 8 it is at most seven since at least one factor is inert, and at most five when any factor lies outside \(\pm1\bmod9\), since then \(E_D\ne0\).

For an integral pair, \(B=x+y\) divides \(D\) and contains every inert prime factor. Test the square condition above for these divisors with \(B^3\le4D\). Two choices with complementary split supports would have product at least \(D\), which is impossible for \(D>16\). Thus in class 8 there are at most four choices, since there are at most three split factors. In class 7 there are at most eight choices, decreasing to seven for all sufficiently large \(v\) since \(B=1\) is excluded by Siegel when all four factors are split. This last short test uses no cubic character computations. It applies to an infinite subset of coordinates at each level, with no implication yet that one must succeed.

As a finite check, I enumerated odd squarefree \(7\le D\le5000\) in classes \(7,8\bmod9\) and primitive pairs with denominators through 12, up to exchange, by testing positive divisors \(x+y\) of \(Dt^3\) against the difference square. All 105 pairs found among 503 levels admit a vector of the required support satisfying the transpose equation, the dyadic equivalence and the indicated implications at primes through 11. Among the 354 levels meeting the full rank condition the square criterion correctly distinguished 31 integral levels. This computational check is separate from Lean.

## Fixed-level families and least pairs

Through the uniformity section \(Y\) measures the coordinate, independently of the notation of PowerSaving. Use the [fixed congruence progression](fixed_coordinate_rank.md) with \(z=-sv\), \(Y<v\le2Y\), and
\[
       D=sn+v^3\ \text{odd},\qquad D\bmod9\in\{7,8\},
                    \qquad D\bmod7\in\{1,2,5,6\}.
\]
Keep squarefree values. The fixed cubic is separable with no fixed square divisor, so [Hooley's squarefree sieve](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-power-free-values-of-polynomials/6D363FABBDA7487687237A23BACA693F) gives \(N\gg_nY\). For a cube level, the distinct linear and quadratic factors give the same conclusion by the elementary sieve, treating the resultant primes separately. The indicated local tests give integral pairs over every \(\mathbb Z_q\). Since \(D\) is squarefree the parity of its inert count is determined by \(D\bmod3\), giving root number \(-1\) in both classes. The same rank inputs as above apply. Negating both companions if needed preserves their denominators.

Write \(E_D:x^3+y^3=D\), origin \([1:-1:0]\). For each selected \(D\) choose a least pair \(P\). Then \(P\notin 2E_D(\mathbb Q)\). Indeed if \(P=2R,\ R=(a/d,b/d)\) in primitive integral coordinates, then \(a,b\) are coprime by squarefreeness. The doubled point, up to sign and exchange, has one coordinate
\[
                     \frac{a(a^3+2b^3)}{d(a^3-b^3)}.
\]
The numerator is prime to \(d\) and its gcd with \(a^3-b^3\) divides 3. Since \(D>2\) is squarefree, \(a,b\) are nonzero, distinct and not opposite. Thus \(|a^3-b^3|\ge7\), contradicting minimality.

For \(q\nmid 6D\) dividing the denominator of \(P\), reduction gives a boundary flex, of order dividing 3. It must be a multiple of every integer \(m\) prime to 3. For \(q\nmid m\) the fiber \([m]^{-1}P\) is finite étale over \(\mathbb Z_q\) by good reduction and properness. Thus its splitting field is unramified there and Frobenius must fix a member. This criterion involves no bound on the height of \(P\).

## A short prime average for bounded degree representations

Here is the analytic tool for both assertions. Let a family of at most \(Y^3\) complex representations \(\rho_i\) of \(\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\) have bounded dimensions and factor through Galois extensions of bounded degree. Assume each is a sum of monomial representations (induced from linear characters), and the product of primes in an excluded set \(B_i\), containing the ramified primes, is at most \(Y^C\). Put \(\lambda_i(q)=\operatorname{tr}\rho_i(\operatorname{Frob}_q)\), set to zero on \(B_i\), and extend multiplicatively on squarefree integers, by zero on nonsquarefree integers. Suppose each \(\rho_i\) shares an irreducible constituent with at most \(J\ge1\) family members counting itself.

There are constants \(\sigma>0,A>0\) depending only on these fixed bounds, with \(A\sigma>10\), such that for \((\log Y)^A\le Q\le Y\) and **any** set \(U\) of \(m\ge Q^{1-\sigma}\) primes in \((Q,2Q]\),
\[
          \left|\sum_{q\in U}\lambda_i(q)\right|\le m Q^{-\sigma}
          \quad\text{except for } O(JY^{1/4})\text{ indices}.             \tag{10}
\]
The exceptional indices may depend on \(U\).

For the proof, take a nonnegative smooth cutoff \(w\) equal to one on \([0,1]\) and supported on \([0,2]\) on the positive half-line. For disjoint constituents the Gram entry
\[
             \sum_a w(a/M)\lambda_i(a)\overline{\lambda_j(a)}
                          \ll M^{3/4}Y^{C_1}
\]
follows by Mellin inversion. Indeed the Dirichlet series is \(L(s,\rho_i\otimes\overline{\rho_j})\) times an Euler product bounded by \(Y^{o(1)}\) on \(\Re s\ge3/4\). The good factors are \(1+O(q^{-3/2})\) after matching the linear terms. At excluded primes use \((1+q^{-3/4})^{O(1)}\). On the compositum the tensor is a sum of inductions of linear characters, by decomposing pairs of monomial basis lines into orbits. All inducing characters are nontrivial since there is no invariant. Artin induction of \(L\)-functions and reciprocity thus give a product of entire Hecke \(L\)-functions. Use [Lemke Oliver–Thorner–Zaman, §4, Lemma 4.1](https://arxiv.org/pdf/2012.14422#page=16) for a polynomial bound in \(Y,1+|\Im s|\). Indeed the compositum discriminant is \(Y^{O(1)}\) by bounded degree and ramification support. Locally the different exponent is at most \(e-1+e v_q(e)\) for ramification index \(e\), by differentiating an Eisenstein polynomial over the maximal unramified subfield. The conductor–discriminant formula bounds the conductor of each irreducible constituent. This argument uses no general Artin holomorphy conjecture.

For overlapping constituents the trivial bound is \(M(\log(2M))^{O(1)}\) by the divisor bound in mean. Choose \(L>4(C_1+4)\), \(t=\lceil L\log Y/\log(2Q)\rceil\), \(M=(2Q)^t\). The maximum absolute row sum and duality give
\[
          \sum_i\left|\sum_{a\le M}b_a\lambda_i(a)\right|^2
                   \ll JM(\log M)^{O(1)}\sum_a |b_a|^2 .
\]
Take \(b_a=t!\) on products of \(t\) distinct members of \(U\), zero otherwise. Its squared norm is at most \(t!m^t\). If \(|S_i|=|\sum_U\lambda_i(q)|>mQ^{-\sigma}\), then the inner sum has modulus at least \(|S_i|^t/2\). To see this, expand the ordered distinct sum by inclusion–exclusion as the signed sum over permutations of products of power sums, one per cycle. The identity contributes \(S_i^t\). The relative error is at most
\[
             \sum_{h=2}^t (td\sqrt m/|S_i|)^h=o(1)
\]
by grouping permutations moving \(h\) letters, since the dimensions are at most \(d\) and the moved letters lie in at most \(h/2\) cycles. Consequently the number exceptional is
\[
       \ll J(\log M)^{O(1)}(2tQ^{3\sigma})^t\ll JY^{1/4}.
\]
For instance take \(\sigma=1/(100(L+2))\), then \(A>20/\sigma\). This proves (10).

## Simultaneously omitting a list of primes

The Galois action on the four halves of \(P\) lies in \(\operatorname{AGL}_2(\mathbb F_2)=S_4\). Its linear quotient is \(S_3\) since the nonidentity 2-torsion has \(x=y\) and \(x^3=D/2\). Its translation kernel, invariant under this \(S_3\), is either full or zero. A subgroup of order six would fix a letter, contradicting indivisibility. So the group is \(S_4\), with quadratic subfield \(K=\mathbb Q(\omega)\) and \(S_3\)-field \(K(\sqrt[3]{D/2})\).

Let \(u_i,v_i\) be the characters of the standard three-dimensional representation of \(S_4\) and the standard two-dimensional representation inflated from \(S_3\), for coordinate \(i\). Both are monomial. For the former, use the three lines generated by permutations of \((1,1,-1,-1)\), and for the latter the two eigenspaces of the order-three subgroup. Outside \(6D\) put
\[
                 H_i(q)=1+v_i(\operatorname{Frob}_q)-u_i(\operatorname{Frob}_q),
\]
and put \(H_i=0\) at excluded primes. The value is 4 on double transpositions, 2 on four-cycles, zero otherwise. Thus positivity forces integrality at \(q\).

For both character families in (10) one takes \(J=1\). The two representations are irreducible and faithful on \(S_4\) and \(S_3\), respectively. Coincident representations in one family would give the same \(S_3\)-field. But the classes of \(D_i/2\) modulo cubes in \(K\) generate distinct lines. The common valuation at 2 forces any proportionality scalar to be 1 and the remaining valuations recover \(D_i\).

Take \(\sigma\) in assertion 1 small enough that (10) applies with \(3\sigma\) in its place, enlarging \(A\) so \(A\sigma>10\). For **any** subfamily \(I\) of at least \(Y^{1/2}\) coordinates, at most \(Q^{1-3\sigma}\) primes in \((Q,2Q]\) have
\[
                 \sum_{i\in I} H_i(q)<(1-Q^{-\sigma})|I|.
\]
Indeed if there were more, apply (10) with this bad set as \(U\). On averaging over \(U\) the left side is
\[
              |I|(1+O(Q^{-3\sigma}))+O(Y^{1/4})
\]
by expanding each \(H_i\), since omitting \(O(\log Y)\) excluded primes per index costs \(o(Q^{-3\sigma})\) in the mean. This contradicts the strict deficit.

Choose the primes successively from the prescribed sets, retaining coordinates for which every selected \(H_i(q)>0\). Given any successful prefix, a uniform draw from the next set retains at least a fraction \((1-Q^{-\sigma})/4\) of the current coordinates except with probability \(\le Q^{-2\sigma}\). The available set remains larger than \(Y^{1/2}\) throughout. Since \(kQ^{-\sigma}=o(1)\), the product of retention fractions exceeds \(1/(2\cdot4^k)\). This works even if each set is chosen after the previous primes are known. For independently prescribed sets, collisions have probability \(O(k^2 Q^{-1+\sigma})\), so conditioning on distinctness preserves the bound. This proves assertion 1. For instance every prescribed interval in \([Q,2Q]\) of length \(Q^{1-\sigma/2}\) supplies such a set by [the prime number theorem in short intervals](https://math.mit.edu/~drew/MITNT/KaisaMatomakiSlides.pdf#page=10).

## Making the omitted proportion tend to one

We use split auxiliary primes \(\ell\equiv1\bmod3\), all \(\ell\ge7\), and only finitely many at a time. First \(P\) is indivisible by any such \(\ell\) for sufficiently large \(D\). Use the [three-isogeny](fixed_coordinate_rank.md) to \(Y'(Y'+D)=X'^3\) and scale to the fixed curve of parameter one. For a rational point \(R=(a/d,b/d)\) the resulting abscissa is
\[
          X_0=-ab/(d^2D^{2/3}),\qquad
          2\log d+\tfrac23\log D\le h(X_0)\le 3\log d+\log D .
\]
Here \(h\) is absolute logarithmic height. No prime of \(Dd\) can divide \(ab\), since it would divide both numerators. Thus \(d^6D^2\) survives in the denominator of \(X_0^3\). The upper bound follows from \(|ab|\le a^2-ab+b^2\le Dd^3\). On this fixed elliptic curve \(h(X_0)\) differs from twice the canonical height by \(O(1)\), uniformly over algebraic points [Silverman, VIII.9](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=264). If \(P=\ell R\), the upper bound for \(P\) is at most \(1.5\) times the lower bound for \(R\) by minimality. Quadraticity contradicts this for large \(D\), even for any integer multiplier of absolute value at least two. In particular in rank one every least point is then a generator.

Let \(\mathcal L\) be a fixed finite set of the split primes, with some prime \(p_0\mid D\) outside \(\mathcal L\). For fixed \(\mathcal L\) this is automatic for large squarefree \(D\). Write \(V_\ell=E_D[\ell]\), \(V=\prod V_\ell\), \(C=\prod_{\ell\in\mathcal L}(\mathbb F_\ell^\times)^2\). On \(E_1\) the torsion Galois group over \(K\) is \(C\). Indeed \(\omega\) acts on the curve via multiplication on one homogeneous coordinate fixing the origin. Its two eigenlines are interchanged by complex conjugation. At either place of \(K\) over \(\ell\), write \(\ell=\pi\bar\pi\) in \(\mathbb Z[\omega]\). One of the degree-\(\ell\) endomorphisms has unit derivative, hence étale kernel at good reduction. Inertia fixes this line, and acts on the other through the full cyclotomic character by the Weil pairing since \(K_\pi=\mathbb Q_\ell\). The opposite place supplies the other factor. Inertia here is trivial on every other torsion module. The joint torsion field over \(K\) for \(E_1\) is unramified at \(p_0\), hence disjoint over \(K\) from \(K(\sqrt[3]D)\). In this latter field \(E_D\) becomes \(E_1\) by division of both coordinates by \(\sqrt[3]D\). The torsion image over \(K\) on \(E_D\) remains \(C\), even for \(\ell\mid D\), since the twist acts by diagonal matrices. Over \(\mathbb Q\) we therefore obtain \(C\rtimes C_2\), with the involution simultaneously interchanging the lines.

On all the division fibers \([\ell]^{-1}P\) the joint group is
\[
                  G=V\rtimes(C\rtimes C_2).
\]
Indeed the translations over the torsion field project nontrivially onto each \(V_\ell\). Otherwise an \(\ell\)-division point is defined over the torsion field, giving a cocycle \(b\) of \(C\rtimes C_2\) on \(V_\ell\). Comparing \(b(gc)\) with \(b(cg)\) for the central scalar \(c=-1\) shows \(b\) is a coboundary since \(1-c\) is invertible. This gives a rational \(\ell\)-division point, already excluded. Each projection is full by irreducibility under the diagonal matrices and the interchange. The distinct prime orders give the full direct product of translations.

For uniform random group elements, condition on the \(C_2\) component. The affine maps are then independent over \(\ell\). Their probabilities of having a fixed point are
\[
               (1-1/\ell)^2\quad\text{on the diagonal coset},
               \qquad 1-1/\ell\quad\text{on the other coset}.
\]
In one dimension the sole obstruction is scalar one with nonzero translation. In the interchanging case the product of the two scalars must equal one for an obstruction, then solvability costs one linear condition. Thus the proportion fixing a point on **every** fiber is at most \(\exp(-\sum_{\mathcal L}1/\ell)\).

For clarity, the passage to varying \(D\) does not assume joint disjointness of the torsion fields. Every irreducible representation of \(G\) is monomial. Decompose into weight spaces of \(V\). The stabilizer of one weight in \(C\rtimes C_2\) has an abelian subgroup of index at most two, so its irreducibles are monomial by the same eigenspace argument. The weight extends trivially on its stabilizer and induction recovers the representation.

At any \(p\mid D,\ p\notin\mathcal L\) inertia projects in the torsion action onto the diagonal copy \(\Delta\) of \(\mu_3\), since the curve is the twist of \(E_1\) by \(\sqrt[3]D\) and \(E_1\) has good reduction here. This copy acts without nonzero fixed vectors on every \(V_\ell\). The normal closure of inertia therefore contains \(V\) by commutation with translations, and then \(\Delta\). Consequently each irreducible representation either factors through
\[
               G/(V\rtimes\Delta)
\]
or ramifies at **every** prime of \(D\) outside \(\mathcal L\). The quotient is fixed across the family, since modding out \(\Delta\) removes the twist in the torsion action. Outside \(6D\prod_{\mathcal L}\ell\) the field is unramified. Thus for a fixed \(\mathcal L\), varying irreducibles in the second case can agree only for squarefree \(D\)'s with identical support outside \(\mathcal L\).

Expand the simultaneous fixed-point indicator in irreducible characters. On the fixed quotient ordinary fixed-field Chebotarev applies. For the remaining characters apply (10) with \(J\le2^{|\mathcal L|}\), one family per irreducible. For any \(Q\) in the stated range above the corresponding threshold, the prime mean on \((Q,2Q]\) is therefore bounded by
\[
                   \exp(-\sum_{\mathcal L}1/\ell)+o(1)
\]
except on \(O_{\mathcal L}(Y^{1/4})\) coordinates. Counting the excluded primes separately costs \(O_{\mathcal L}((\log Y)/\#U)\) for the full dyadic prime set \(U\).

Finally take all split \(\ell\le H\). First take \(H\) large enough in terms of \(\epsilon\), using divergence of \(\sum_{\ell\equiv1\ (3)}1/\ell\), then \(A\) large enough for the finitely many representations. Dyadic summation from \(Q\) down to \(\sqrt Q\), enlarging \(A\) once, costs at most \(O_H(Y^{1/4}\log Y)\) exceptional coordinates. The smaller primes are negligible. This proves assertion 2.

The obstruction here to claiming a prescribed list is quantitative. In (10) the large set of primes supplies the many distinct squarefree products in the proof. A singleton gives none when \(t>1\). Allowing the coordinate to grow increases the threshold in that estimate. No bound on the remaining prime factors or on the total height of a least pair follows.

## Uniformity down to the natural coordinate scale

With an additional external result, assertions 1 and 2 hold uniformly for **every** admissible \(0<|n|\le Y^3/2\), with \(N\gg Y\varphi(|n|)/|n|\gg Y/\log\log Y\). For example \(Y=2X^{1/3}\) works for every \(0<|n|\le X\) in the admissible classes. The extra input here is [the external Vojta theorem A, lines 238–251](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L238-L251), used as stated without independent verification. No such input is needed above for fixed \(n\).

Only the uniform supply of squarefree \(D\)'s needs proof. For \(0<m\le 9Y^3\), the number of distinct \(v\) with
\[
               Y<v\le2Y,\quad (v,n)=1,\quad v^3+sn=mb^2
                       \quad (b\in\mathbb Z)
\]
is bounded by an **absolute constant** independent of \(Y,m,n\). To see this, put all the points
\[
   x=v/(sn)^{1/3},\qquad y=b\sqrt{m/(sn)}
\]
on the fixed elliptic curve \(E:y^2=x^3+1\), with infinity \(O\). Use common choices of roots. They lie in one field of degree at most six, unramified away from \(6mn\). The normalized log discriminant of each subfield is at most \(6\log Y+O(1)\) by the local different bound in (10).

On \(E^k\), \(k=100\), blow up \((O,\ldots,O)\) with exceptional divisor \(B\), giving canonical divisor \((k-1)B\) up to linear equivalence. Use for \(A\) the pullback of the sum of the \(k\) copies of \([O]\), which is big. For any tuple from this list,
\[
        h_A=\tfrac k2\log Y+O_k(1),\qquad
        h_B\ge\tfrac12\log Y-O_k(1).
\]
Indeed the abscissa has pole divisor \(2[O]\) and height \(\log v\) by coprimality. The local height of the center is the minimum of the local heights of the \(k\) origins, each given by \(\frac12\log^+|x|_w\) up to bounded errors zero at almost all places. This follows by taking the maximum norm of a set of generators of the center ideal, as in [the fixed blowup argument](Dec26Global63Modular.md). At finite places these expressions coincide for all the points, giving \(\frac16\log|n|\) in total. At the infinite places their minimum gives at least \(\frac12\log Y-\frac16\log|n|\).

Vojta with empty boundary, degree bound six and tolerance \(1/8\) would give
\[
                 (k-1) h_B\le6\log Y+\tfrac18 h_A+O(1)
\]
outside a fixed proper closed subset. This is impossible for large \(Y\). Map this subset down to \(E^k\), then to \((\mathbb P^1)^k\) by the finite abscissa map. Its image is still proper, so every tuple of abscissae lies on a fixed nonzero polynomial in \(k\) variables. A Cartesian power with more elements in each factor than the degree cannot do this, by successive univariate interpolation. This proves the bound, including small \(Y\) by enlargement of the constant.

Use one [admissible progression](uniform_fermat_slices.md) modulo \(126\), and impose \((v,n)=1\). The factors \(2,3,7\) dividing \(n\) already see units \(v\) there. Inclusion–exclusion gives main term
\[
               \frac{Y}{126}\prod_{\substack{p\mid n\\p\nmid126}}(1-1/p)
\]
with error \(O(2^{\omega(|n|)})=Y^{o(1)}\). Removing \(p^2\mid D\) for each \(p\le\sqrt Y\) away from \(126n\) costs at most \(3/p^2\) times this main term plus \(O(2^{\omega(|n|)})\), by the three simple roots bound and the same inclusion–exclusion. These fractions sum to at most \(3\sum_{j\ge5}j^{-2}\le3/4\). Through \(p\le Y(\log Y)^{1/3}\) the remaining primes cost \(O(Y/(\log Y)^{2/3})\), using \(O(1)\) candidates per prime. Larger primes give \(m=D/p^2\ll Y/(\log Y)^{2/3}\), hence the same total cost by the absolute bound just proved. This gives the claimed supply. The proof of (10) and both applications above are uniform for these families.

## Two further bounds using the external Dedekind ERH

In this section alone add the [external critical-line statement for Dedekind zeta functions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L11-L29). As with finiteness above I use its statement and have not audited its proof. Fix \(L=\log X\). Then the following strengthenings hold.

* At **every** large squarefree \(D\) prime to 6 admitting a rational pair, the least denominator \(t\) satisfies
  \[
                    \sum_{\substack{q\mid t\\q>(\log D)^2}}\frac1q
                              \ll\frac{\log\log\log D}{\log\log D}.               \tag{11}
  \]
  All sums over \(q\) in this section are over primes. There is no height hypothesis.
* In [PowerSaving](Dec26PowerSaving.md) the cutoff may be increased to \(B=bL\log L\) for an absolute \(b>0\), with at least \(X^{1/3-6b}\) distinct coordinates outside \(O(X^{1-\eta})\) levels. The same two exceptions at 3 and 7 apply, and for these same coordinates
  \[
            \sum_{\substack{q\mid t\\q>B}}\frac1q
                \le \frac59\log 2+o(1),\qquad
            \frac{\varphi(t_*)}{t_*}\ge 2^{-5/9}-o(1),             \tag{12}
  \]
  where \(t_*\) removes the exceptional prime powers allowed at that level. In particular even with both exceptions included the reciprocal sum over **all** prime divisors of \(t\) is eventually below \(0.87\).
  At the original cutoff \(bL\) the same proof retains the coordinate count \(X^{1/3}\exp(-O(L/\log L))\) and gives (12).

### Sieve on division fields

In the division-field argument above, fix one prime \(p_0\mid D\). Use any finite list of auxiliary primes \(\ell\ge5,\ \ell\ne p_0\), including inert primes. The previous least-height and translation arguments also apply at \(\ell=5\). The Cartan factor for inert \(\ell\) is now \(\mathbb F_{\ell^2}^{\times}\) and complex conjugation interchanges the two embeddings, acting on scalars by \(\ell\)-th powers. Here are the details ensuring the full product and the new probabilities.

* On \(E_1\), commuting with \(\omega\) gives the upper bound \(\mathbb F_{\ell^2}^\times\) over \(K\). At the place of \(K\) over \(\ell\) the special fiber has no geometric \(\ell\)-torsion point other than the origin. Indeed any nonzero geometric torsion point of order \(\ell\) would generate \(\ell^2\) points by the action of \(\mathbb Z[\omega]/(\ell)\), contradicting the zero derivative of the degree-\(\ell^2\) map. Its formal series thus has order \(\ell^2\) modulo \(\ell\), with linear term \(\ell T\) before reduction. Every nonzero point of order \(\ell\) has formal parameter of valuation \(1/(\ell^2-1)\), since the linear and degree-\(\ell^2\) terms must balance. Hence its inertia orbit has size at least \(\ell^2-1\), proving equality. Other auxiliary torsion is unramified here. Disjointness from \(K(\sqrt[3]D)\) at \(p_0\) works as before. The inert action is irreducible even before adjoining the involution.
* For inert \(\ell\) and split \(q\) the random linear part is scalar over \(\mathbb F_{\ell^2}\). The obstruction is scalar one with nonzero translation, of probability \(1/\ell^2\). For inert \(q\) the linear part is \(x\mapsto ax^\ell\) with uniform \(a\ne0\). It has eigenvalue one precisely when the norm of \(a\) is one, of probability \(1/(\ell-1)\). Then a fixed point for the affine map requires one linear condition, giving obstruction probability \(1/\ell\).

For \(d\) the product of the auxiliary primes, the degree of the joint field over \(\mathbb Q\) is at most \(2d^4\), and its log discriminant is \(O(d^4\log(6dD))\) by the local different bound used above.

Count primes \(q\in(P,P+U],\ 1\le U\le P\) away from \(6D\), in each of the two classes modulo 3 separately. For an auxiliary \(\ell\) let the sieving event be **absence** of any fixed point on \([\ell]^{-1}P_D\), where \(P_D\) is our least pair. A denominator prime escapes every event at \(\ell< P\). For \(d\) squarefree supported on the eligible \(\ell<P\), the count satisfying every event for \(\ell\mid d\) is
\[
       g(d)\,\frac{\operatorname{Li}(P+U)-\operatorname{Li}(P)}2
                     + O\big(d^4\sqrt P\log(6DP)\big),
\]
where \(g\) is multiplicative, with \(g(\ell)=1/\ell\) for inert \(q\). For split \(q\) it has \(g(\ell)=2/\ell-1/\ell^2\) on split \(\ell\) and \(g(\ell)=1/\ell^2\) on inert \(\ell\). This follows from the affine probabilities and [Grenié–Molteni, Theorem 1.1](https://arxiv.org/pdf/1709.07609#page=2). Their weighted error carries the class proportion, so summing classes, removing prime powers and partial summation give this bound for \(d\le P\). Primes over \(6D\) cost \(O(\log(6D))\).

For \(2\le R<\sqrt P\), an upper-bound Selberg sieve gives
\[
       \#\{P<q\le P+U:q\mid t\}
       \ll \frac{U}{\log P\log R}+
                    R^{10}\sqrt P\log(6DP).                      \tag{13}
\]
Indeed on squarefree eligible indices \(d\le R\) put \(h(\ell)=g(\ell)/(1-g(\ell))\), extend multiplicatively, and set \(G=\sum_{d\le R}h(d)\). Use a squared divisor sum over the events with \(\sum_{r\mid d,\ d\le R}\lambda_d g(d)=\mu(r)h(r)/G\) for each \(r\le R\). Inversion gives \(\lambda_1=1\), \(|\lambda_d|\le1\) by including all divisors of \(d\) in the normalizer with each coprime complementary index \(m\le R/d\). The main quadratic form is \(1/G\) by expanding \(1/g((d,e))=\sum_{r\mid(d,e)}1/h(r)\), and the errors give the second term in (13). To bound \(G\) take the product of \(1+h(\ell)\) through \(R^{1/8}\). Its mean \(\log d\) under the normalized weights is \(\sum g(\ell)\log\ell\le(1/4+o(1))\log R\), hence at least half its mass has \(d\le R\). In either case \(\sum_{\ell\le u}g(\ell)=\log\log u+O(1)\) by Mertens in progressions, giving \(G\gg\log R\) even omitting \(p_0\).

Take \(U=P=2^j(\log D)^2\). Through \(j\le 100\log(2+\log\log D)\) the ordinary prime bound gives reciprocal mass \(O(\log(2+\log\log D)/\log\log D)\). Above this range take \(R=2^{j/100}\) in (13). After division by \(P\), the errors are \(O((1+j)2^{-2j/5})\) and the sum of main bounds is
\[
                 \ll\sum_{j\ge1}\frac1{j(j+\log\log D)}
                        \ll\frac{\log\log\log D}{\log\log D}.
\]
This proves (11). Also, for \(0<\epsilon<1/2,\ U=P^{1/2+\epsilon}\) and \(P\ge(\log D)^{4/\epsilon}\), take \(R=P^{\epsilon/40}\). In **every** such interval the least denominator has only \(O_\epsilon(U/(\log P)^2)\) prime divisors. This is \(O_\epsilon(1/\log P)\) of the primes there by the same ERH prime estimate over \(\mathbb Q\). Thus at any admissible level, for any of the individual least pairs selected above and any list of \(k\) such intervals, a uniform independent choice of one prime per interval avoids the denominator except with probability \(O_\epsilon(k/\log P_{\min})\), where \(P_{\min}\) is the smallest left endpoint.

### More simultaneous tests with a short progression for the coordinate

Use \(R=X^\kappa,\ Y=X^{1/10}\), \(\kappa=10^{-5},\ b=\kappa/1000\), and the same \(s,h,\ell\) as in PowerSaving. The period for \(v\) is now only \(M=8\cdot9\cdot7h^2\). Select one class at these primes as before. Move the requirements that \(D=hj\) be a nonzero cube at the remaining tested split primes into the **prime weight** \(g(j)\). Denote this set of split primes by \(S\). Include all the original noncube tests at \(j\) in \(g\), with density factor \(\delta\). Put \(\Delta=3^{-|S|}\). We will also use weights \(g_q\) with one extra test prime \(B<q\le(\log(40X))^2,\ q\ne h\), again imposing both the noncube test at \(j\) and, if split, the cube test at \(q\). The proof is uniform for these \(O(L^2)\) variants. Here \(S,\delta,\Delta\) denote those for the weight under consideration. The fixed progression enforces the special rule at 7. The inert cube conditions hold because \(hj\) has no tested prime divisor.

For each prime \(r\) set
\[
        1+\nu_r(j)=\frac r{r-1}
           \begin{cases}
               3\,1_{\{hj\ {\rm nonzero\ cube}\bmod r\}},&r\in S,\\
               1_{\{r\nmid j\}},&r\notin S.
           \end{cases}
\]
Write \(\nu_d=\prod_{r\mid d}\nu_r\) on squarefree \(d\) and zero otherwise, \(\nu_1=1\). Use the model
\[
       g_0(j)=\delta\Delta\,1_{\{j\equiv1\bmod3\}}\sum_{d\le Y}\nu_d(j)
\]
on \(I\) of PowerSaving. It has \(\|g_0\|_\infty\le X^{o(1)}\) there. Indeed \(\prod_{r\in S}(1+|\nu_r(j)|)\le3^{|S|}X^{o(1)}\) by Mertens, cancelled by \(\Delta\). The other factors cost at most \(2^{\omega(j)}\) times a Mertens product. Also \(\Delta\|\nu_d\|_\infty\le1\) since \(r\in S\) implies \(r\ge13\).

On a progression as in (2) of PowerSaving intersect with \(j\equiv1\bmod3\), obtaining a class \(a'\bmod k'\) if nonempty. The model main term is
\[
   \frac{\delta\Delta |I'|}{k'}\prod_{r\mid k'}(1+\nu_r(a')) ,
\]
since \(\nu_r\) has mean zero and all squarefree divisors of \(k'\) fit the cutoff. The boundary costs \(O(Y^2)\). For primes expand each new cube condition via the two cubic Dirichlet characters modulo \(r\) and the principal character, with coefficients of modulus \(1/3\). The Kummer tests have the same expansion as before. The combined absolute coefficient sum is \(\le X^{2b+o(1)}\) since \(\pi(B)\sim bL\). All conductor log norms, including progression twists, are \(O(L\log L)\). On each nontrivial Kummer term the norm twists remain nonreal. For the trivial Kummer term, Dirichlet orthogonality leaves exactly those cube-character choices supported on \(r\mid k'\), giving the displayed main term. Nonunit classes again have zero main term.

The uniform prime-sum error per primitive character can here be taken as \(O(X^{3/4}L^{O(1)})\). Indeed in the earlier Perron argument take height near \(X\) and shift to \(3/4\). The external ERH leaves only the possible pole at 1, since each primitive finite-order Hecke character occurs in the factorization of the Dedekind zeta function of its abelian extension, with the other factors holomorphic away from 1. Unit-band counts are \(O(L\log L)\) by the conductor bound and the logarithmic derivative on the new line and the horizontal segments is \(O(L\log L)\) by separation in real part. This proves (2) with room to spare despite the long product of moduli.

For \(J(m)\) on the selected coordinate progression write \(A_r(n)=\mathbb E_m\nu_r(J(m))\) over \(m\bmod r\), extended to unrestricted \(n\) as in PowerSaving, with \(A_r=1/(r-1)\) at \(r\mid M\). Outside \(S\) the previous weights are unchanged. At \(r\in S\) we obtain
\[
 \begin{gathered}
     A_r=2\quad(r\mid n),\qquad |A_r|\ll r^{-1/2}\quad(r\nmid n),\\
     \mathbb E_{n\bmod r}A_r=0,\qquad \mathbb E_{n\bmod r}|A_r|^2\ll1/r .
 \end{gathered}
\]
Indeed \(v\bmod r\) is uniform and \(hJ=sn+v^3\). Apply the same Weil bound as in the coordinate selection and average over \(n\). Every \(1+A_r>0\) by the Hasse argument for \(r\ge13\).

In the finite inverse of PowerSaving put \(B_{r^i}=0\) for \(i\ge1\) also at \(r\in S\). With \(A_d\) the squarefree-supported multiplicative extension, the target for \(S_0(n)=\sum_{d\le Y} A_d(n)\) times the squared inverse sum becomes
\[
                 \prod_{r\mid M\ \text{or}\ r\in S}(1+A_r(n))
                         \ge X^{-o(1)} .
\]
The incomplete triple-product tail in (6) still satisfies (7). In the complete means a tested prime outside \(M\) in \(S\) can have exponent only zero, one or two. One gives zero, and two costs \(O(r^{-1/2})\) after the \(1/4\) Rankin weight, giving a product \(X^{o(1)}\). The incomplete periods now cost at most \(X^{-2/5+6b+o(1)}\), since even the supremum norm sum of the \(A_d\)'s is \(\le 3^{|S|}X^{o(1)}\).

There is also a complete-product tail with \(d>Y\), since the full modulus need not fit the cutoff. Exclude \(n\) for which \(\prod_{r\in S,\ r\mid n}r>X^{1/100}\), costing \(O(X^{0.99}2^{|S|})\) by counting multiples. Otherwise its absolute bound is
\[
     Y^{-1/4}\prod_{r\mid M\ \text{or}\ r\in S}(1+r^{1/4}|A_r|)
                 \le X^{-1/40+1/400+o(1)} .
\]
For \(r\nmid n\) in \(S\) use \(\sum_{r\in S}r^{-1/4}=o(L)\). Among \(r\mid n\) there are only \(o(L)\) distinct factors. Chebyshev as before now gives \(S_0(n)\ge X^{-o(1)}\) off a power-saving exceptional set.

The model sum on the progression is \(\delta\Delta T S_0(n)+O(Y^2)\). The same Weyl and Parseval proof gives an error at most \(T X^{-5b}\) in replacing it by the prime sum except on \(O(X^{1-\kappa/5+10b+o(1)})\) levels per choice. There are only \(X^{o(1)}\) choices, including all extra \(q\), so \(\eta=\kappa/8\) works. Since \(\delta\Delta\ge X^{-3b}\), the leading term dominates. With the original shorter \(B=bL\) one has \(\delta\Delta\ge\exp(-O(L/\log L))\) and the product above is bounded below by \(\exp(-O(\sqrt B+1))\) even with one extra test.

### Controlling the gap in (11)

Return to the base weight and its \(S_0\). For an extra split \(q\) write \(A'_q\) for its modified local mean. The ratio of the modified sum \(S'_0\) to \(S_0\) is
\[
            \frac{1+A'_q}{1+A_q}+O(X^{-1/100+o(1)})
                   \ge 1-O(q^{-1/2})-O(X^{-1/100+o(1)}).
\]
Indeed the expansions with and without \(q\) both factor up to the tail \(\sum_{Y/q<d\le Y,\ q\nmid d}A_d\). Its mean square is \(\ll X^{-1/20+o(1)}\) by the same singleton argument with two variables and Rankin factor \((q/Y)^{1/2}\), and the needed \(X^{-1/100}\) threshold holds simultaneously after discarding \(O(X^{0.98})\) levels. At inert \(q\) the local means are unchanged.

Consequently on each retained progression, weighting coordinates by their prime weight, the probability of success at an extra \(q\) is at least \(\alpha_q-O(B^{-1/2})\), where \(\alpha_q=2/3\) at inert \(q\), \(2/9\) at split \(q\). Put \(W=\sum\alpha_q/q\) over the extra primes. The mean reciprocal sum of successful tests is at least \(W-O(B^{-1/2})\), and the sum is bounded by an absolute constant. Hence at least a proportion \(\gg1/\log L\) of the weight has successful sum \(\ge W-1/\log L\). Each such success excludes that divisor of the least denominator by the [arithmetic tests](Dec26Image63Frequency.md). The individual weight is \(O(L)\), proving the asserted coordinate counts. By Mertens in progressions the total harmonic sum over the gap is \(\log 2+o(1)\) and \(W=(4/9)\log 2+o(1)\). Omitting \(q=h\) costs \(o(1)\) if it is prime. Since \(D\le40X\), (11) gives (12) by taking logs of Euler's product. The two exceptional primes cost at most \(1/3+1/7\) in the full reciprocal sum.

This last bound permits primes of arbitrarily large size. It gives no upper bound on the denominator itself or an integral pair.

# A positive square detector on primes of polynomial size

There is an absolute \(a>0\) such that for every sufficiently large integer \(N\) there are positive rational weights of total mass one on at most \(N\) primes
\[
                  N<p\le N^a,\qquad p\equiv2\bmod3,
\]
with
\[
               \sum_p w_p (v/p)=1_{\{v\text{ is a square}\}}
                          \qquad(1\le v\le N).
\]
The same conclusion holds on each dyadic prime interval \((X/2,X]\) with \(X=P^A,\ P=(12N^2)^2\), for any sufficiently large **fixed** \(A\). The constants are uniform for \(A\) in a fixed compact interval of sufficiently large exponents. This supplies finite prime tests at a prescribed three-cube level with only polynomial-size primes and no character products in the final count. Estimating the resulting signed count remains an exact-level problem.

## Prime distribution with a possible exceptional zero

Let \(\chi_u\) be the primitive real character of \(\mathbb Q(\sqrt u)\) for each squarefree \(1<u\le N\), and put \(\chi_1=1\). All these characters are even and distinct. Work with primitive inducing characters when multiplying. Let \(\mathcal T\) be the set of distinct \(\chi_u\chi_v\), including the pairs with index \(1\), and let \(\rho=\chi_{-3}\). No element of \(\mathcal T\) equals the odd character \(\rho\). The conductor of any element of \(\{1,\rho\}\mathcal T\) is at most \(12N^2=\sqrt P\), since a squarefree kernel of a product is at most \(N^2\).

The input is Montgomery and Vaughan's effective version of Gallagher's prime number theorem. For \(P,X\) in the range \(\exp(\sqrt{\log X})\le P\le X^{c_4}\), let
\[
  S(\chi)=\sum_{X/2<p\le X}\chi(p)\log p,\qquad
          \Delta=1\text{ or }(1-\beta)\log P
\]
according as there is no exceptional character or the distinguished primitive quadratic character \(\xi\) has exceptional zero \(\beta\). Then the sum, over all primitive characters of conductor \(\le P\), of the absolute errors in \(S(\chi)\) is \(O(X\Delta\exp(-c_3\log X/\log P))\). The main terms are zero except for the principal character's count of integers \(m\in(X/2,X]\) and \(-\sum_{X/2<m\le X}m^{\beta-1}\) for \(\xi\). Crucially the displayed \(\Delta\) multiplies the *whole error sum*. The dyadic interval is a direct choice of their parameters \(x=X,\ h=X/2\). Fixed sufficiently large \(A\) satisfies both range conditions for large \(N\). [Montgomery and Vaughan, *The exceptional set of Goldbach's problem*, Lemmas 4.1 and 4.3, including the sentence after (4.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf#page=3)

Start with \(H=\{1,\rho\}\). If \(\xi\) exists and belongs to \(H\mathcal T\), enlarge \(H\) by \(\xi\). For sufficiently large \(N\), \(\xi\) cannot be the fixed character \(\rho\), by the nonzero value of \(L(1,\rho)\) and the decreasing exceptional window. All characters in \(H\mathcal T\) after this enlargement have conductor at most \(P\). For \(\eta\in\mathcal T\setminus H\), no \(h\eta,\ h\in H\), is principal or exceptional. In the case where no enlargement occurred, this follows directly from the selection rule for \(\xi\).

Take logarithmic prime measure on the cell \(\rho(p)=-1\). If \(H\) was enlarged, split the cell into \(\xi(p)=\pm1\), normalize each cell separately, and give them equal probability. Otherwise simply normalize the single cell. Each cell has logarithmic mass at least a constant times \(X\Delta\). To check this, expand its indicator in the characters of \(H\). Without enlargement the mass is \(\asymp X\). With enlargement the smaller main term is one fourth of \(\sum_m(1-m^{\beta-1})\) on the interval. This is \(\gg X\min(1,(1-\beta)\log X)\gg X\Delta\), since \(\Delta\) is absolutely bounded. The total error is \(O(X\Delta e^{-c_3 A})\), absorbed by a fixed choice of \(A\). All prime arguments exceed the conductors, so passage to primitive inducing characters costs nothing here.

For the resulting probability \(\mu\) one has
\[
              \sum_{\eta\in\mathcal T,\ \eta\ne1}
                         |\mathbb E_\mu \eta(p)| < 1/4.
\]
Any nontrivial \(\eta\in H\cap\mathcal T\) has zero mean by the equal weighting, since it is neither \(1\) nor \(\rho\). For the others expand each cell indicator and sum the absolute errors. Multiplication by each fixed \(h\in H\) is injective on characters, so each of the at most four resulting sums is bounded by the full Gallagher error. On dividing by the cell mass the bound is \(O(e^{-c_3 A})\), independent of the number of tested characters. Enlarge the fixed \(A\) to get \(1/4\).

## Exact positive weights

Index the symmetric matrix \(G\) by the squarefree \(u\le N\), including \(1\), and put \(G_{uv}=\mathbb E_\mu(\chi_u\chi_v)\). The diagonal is one. In each column all the off-diagonal products are distinct nontrivial elements of \(\mathcal T\). Thus \(\|G-I\|_1<1/4\) in the maximum column-sum norm. For \(c=G^{-1}e_1\) we have \(\|c-e_1\|_1<1/3\) by the geometric series. Set
\[
              w'_p=\mu_p\sum_{u}c_u\chi_u(p).
\]
All of these weights are positive on the support and \(\sum_p w'_p\chi_u(p)=1_{\{u=1\}}\) exactly. In particular their sum is one. The zero vector therefore belongs to the convex hull of the prime sign vectors with their principal coordinate omitted. An affinely independent supporting set gives at most the number of indices, at most \(N\), and its barycentric coordinates are rational by solving the full-column-rank system over \(\mathbb Q\). These give the claimed \(w_p\). At \(p>N\), each symbol \((v/p)\) equals that of the squarefree kernel of \(v\).

## Two consequences at one prescribed integer

In the [unique-square interval test](total_sum_semiprime_test.md), use \(N=64B^2\), let \(J_{d,x}\) be its candidate set with the distinguished value removed, and write \(\mathcal B\) for the box of integer pairs \((d,x)\). On that box the exact number of representing rounded pairs is
\[
    |\mathcal B|-\sum_p w_p\sum_{(d,x)\in\mathcal B}\sum_{v\in J_{d,x}}(v/p).
\]
Indeed each false pair leaves exactly one ordinary square in its interval and each true pair leaves none. This is an unconditionally calibrated, one-prime first moment. The proof yields neither an upper bound below \(|\mathcal B|\) for the character average nor a new integral point at an unspecified fixed level.

There is also an explicit middle-conductor obstruction for random choices of *actual* primes of polynomial size. Use the rectangle, \(D_t,K,r\) in the [smooth-conductor test](Dec26AnalyticSmoothConductor.md), retaining just squarefree \(d\) coprime to 6. For such \(d\), if \(D_n=U^2\) then \(3d\mid U\), because \(3d\) is squarefree. Putting \(u=U/(3d)\) gives \(3du^2=4(n-x^3)-d^3\); modulo four \(u\) is odd, so \(x,(d+u)/2,(d-u)/2\) is an integer triple. In the rectangle all \(D_{n+j}\) are positive for large \(B\), since \(D_n\asymp B^4\) and \(D_{n+j}-D_n=12dj=O(B^3)\).

Put \(N=\lceil B^{30}\rceil\), so every \(D_n,D_{n+j}\) and product \(D_n D_{n+j}\) is covered. Select \(r\) independent primes, each by the theorem in a separate dyadic interval \((2^{i-1}X,2^i X]\), \(1\le i\le r\), \(X=P^A\). As \(2^r=O(B^2)\), all primes are still of polynomial height and the uniform range applies.

Suppose the rectangle contains no representing pair with such a \(d\). Then each \(D_n\) is a nonsquare. For a fixed row, the average central bit is \(1/2\). The joint bit at shift \(j\ne0\) has average \(1/2\) when either \(D_{n+j}\) or \(D_nD_{n+j}\) is a square, and \(1/4\) otherwise. This follows from expansion of the two indicators and the exact prime calibration. Both square events cannot occur at the same row and shift. Let \(A_B\) count row-shift pairs satisfying either event. By rounding, every row contributes at least one, so \(A_B\ge|\mathcal B_{\rm sf}|\gg B^2\). The last bound follows from the elementary squarefree density in classes coprime to 6.

For a given nonempty subset \(E\) of the chosen primes, replace the arithmetic local means in its exact-conductor block by \(1/2\) for the central test and \(1/4\) for each joint test. Denote this idealized block by \(W_E^\circ\), summed on the retained rectangle. Independence gives the exact formula
\[
                           \mathbb E W_E^\circ=-4^{-r} A_B .
\]
The central term has an active factor of mean zero. A joint term also has one except in the two square events; in those cases inactive and active factors alike have mean \(1/4\). For the actual arithmetic means, the Weil estimate gives errors \(O(p^{-1/2})\) at each prime. Their total impact on **all** blocks together is \(O(2^r r B^2 K X^{-1/2})=o(1)\) by telescoping the products, all of whose factors have absolute value at most one.

Consequently, for every fixed \(a_0>1\), the expected signed contribution of the actual nontrivial blocks with \(\big||E|-r/2\big|\le a_0\sqrt r\) is
\[
             -4^{-r}A_B
                \sum_{|s-r/2|\le a_0\sqrt r}\binom rs+o(1) \ \le\ -c
\]
with absolute \(c>0\). The binomial sum is \(\gg2^r\) by its variance \(r/4\). Thus this middle range must contribute a negative constant on average, and does so for at least one choice of polynomial-size primes, whenever the squarefree rectangle is empty of solutions. The low-conductor theorem uses small primes and remains a separate estimate. These statements identify the coherent terms that a fixed-level argument must control.

## A single unshifted character sum and the size of its oscillation

Write \(\mathcal B_{\rm sf}\) for the same rectangle with \(d\) squarefree and coprime to 6, and
\[
          S(p)=\sum_{(d,x)\in\mathcal B_{\rm sf}} (D_n(d,x)/p).
\]
The number \(R\) of representing rounded pairs in this rectangle is **exactly** \(\mathbb E_w S(p)\), by the divisibility \(3d\mid\sqrt{D_n}\) above. This identity uses no shifted tests. Take \(N=\lceil B^{30}\rceil\) so that products of **four** values \(D_n\) are covered. With the full-support corrected weights \(w'\) from the proof, all first, second and fourth moments of \(S(p)\) agree exactly with those of the following Walsh polynomial. Give each rational prime occurring in the values an independent uniform sign \(\epsilon_\ell\), and let
\[
         S(\epsilon)=\sum_{h}m_h\prod_{\ell\mid h}\epsilon_\ell ,
\]
where \(m_h\) counts pairs with squarefree kernel \(h\) of \(D_n\). Each term in the moment expansion has mean one or zero in both models according as the product of its integer values is a square or a nonsquare.

In particular, with \(Z=S-R\), \(V=\|Z\|_2\), we have \(V^2=\sum_{h>1}m_h^2\ge|\mathcal B_{\rm sf}|-R\). Moreover \(\|Z\|_4\le K_0 V\), where \(K_0=3^{b/2}\) and \(b=\max_{h:m_h>0}\omega(h)=O(\log B/\log\log B)\). The degree estimate follows from \(h\ll B^4\) and \(h\ge(\omega(h)+1)!\). For completeness, if \(F=A+\epsilon B_1\) is a real polynomial in independent signs with the last sign isolated, expansion and Cauchy–Schwarz give \(\|F\|_4^2\le\|A\|_4^2+3\|B_1\|_4^2\). Induction bounds the square of the fourth norm by the sum of squared Walsh coefficients multiplied by \(3^{\deg}\). The latter gives the asserted bound, which transfers to the prime measure by its moment equality.

For \(V>0\), interpolation yields \(\mathbb E_{w'}|Z|\ge V/K_0^2\). Its positive and negative parts have equal means. For each sign, the event \(\pm Z\ge V/(4K_0^2)\) has probability at least \(1/(16K_0^4)\), by Cauchy–Schwarz on the portion above that threshold. Thus whenever \(R=0\), in **every** sufficiently large dyadic prime interval of the prescribed polynomial scale there are primes of both signs with
\[
                             \pm S(p)\ \ge B^{1-o(1)}.
\]
The same conclusion holds around the center \(R\) with the preceding explicit thresholds when \(V>0\). A uniform lower bound \(S(p)>-B^{1-\varepsilon}\) for all the tested primes, with fixed \(\varepsilon>0\), would force an integral point in each sufficiently large box where it holds. The two-sign result also explains why such a lower bound would be strong even on represented levels with a small box count.

More precisely there are at least \(X\Delta\, B^{-o(1)}/\log X\) primes of each sign at the displayed threshold when \(R=0\): prior to convex sparsification each prime has corrected mass \(O(\log X/(X\Delta))\). If one uses Siegel's ineffective bound for a real exceptional zero, then \(\Delta\gg_\varepsilon P^{-\varepsilon}\) for every \(\varepsilon>0\); the count is \(X^{1-o(1)}\) in either sign along the fixed polynomial scale. The explicit version just before it uses only Lemmas 4.1 and 4.3. This is a paper result; the original conjecture still needs a mechanism forcing \(R>0\).

# The two reciprocal twists as one incidence equation

The following [Lean equivalence](Dec26MAFourthInverse.lean) works over any field. Given nonzero \(d,a,c\), put
\[
 H=da^3-c^3,\qquad D=dH\ne0,\qquad m=dac.
\]
The [reciprocal equations](Dec27Reciprocal.md)
\[
 R^3+C^3=dc^3,\qquad R^3+A^3=d^2a^3,\qquad R\ne0                  \tag{1}
\]
are soluble if and only if on the **single** curve \(F_D:x^3+y^3=D\) there are two affine points
\[
 L=(A,-C),\qquad L'=(x,y),\qquad A x+C y\ne0
\]
satisfying
\[
            m^2(A x+C y)^2+D^2AC=Dm(C^2x+A^2y).                     \tag{2}
\]
This concerns the matching equations before integral output tests.

Indeed the [fourth coordinates](Dec26MAFourth.lean) are
\[
 X_4=A^2R-AC^2-CR^2,\qquad Y_4=A^2C+AR^2-C^2R.
\]
Their sum of cubes is \((R^3+C^3)(R^3+A^3)(A^3-C^3)\). Take \(x=X_4/m,\ y=Y_4/m\). The two linear equations
\[
        DR=m(A x+C y),\qquad D(R^2+AC)=m(C^2x+A^2y)                 \tag{3}
\]
follow by multiplication. Conversely (2) implies (3) for \(R=m(A x+C y)/D\), and the linear system gives \(X_4=m x,\ Y_4=m y\). The identity on cubes now gives
\[
       (R^3+C^3-dc^3)(R^3+A^3+dc^3)=0 .
\]
The first factor yields (1) immediately. In the second branch replace \((R,C,A)\) by \((-R,-A,-C)\), corresponding to negating both elliptic points. One can therefore solve for either sign of the incidence pair and then take the sign satisfying (1).

The [Lean return theorem](Dec26MAFourthReturn.lean) applies this criterion directly at an integer target \(n\). Let \(d,a,c,u,v\) be rational, with \(u^3+d v^3=nH\). After selecting the sign above, require just the two integer coordinates \(i,j\) given by
\[
       H i=au A+cv C,\qquad H R j=-(c^2u A+da^2 v C).
\]
Then
\[
               n=i^3+\left(\frac{au C^2+cv A^2}{HR}\right)^3+j^3
\]
and the rational middle coordinate is an integer. This gives a sufficient condition at a prescribed \(n\). No step of the theorem supplies the two incidences or these two integer coordinates.

## A rank constraint at three

Here the argument is on paper, using the [coupled descent](Dec26MAReciprocalRanks.md). Keep its hypotheses, in particular \(d\equiv\pm2\bmod9,\ 6\mid a,\ (c,ad)=1,\ (g,6)=1,\ (u,v)=1\), and the integrality of \(X=gC+aud/(A^2+AC+C^2)\). Assume further that \(d\) is odd and \(H\) is a noncube. In the following \(A,C,R\) use the sign giving (1).

Let \(\theta^3=d,\ P_0=(-c\theta,a\theta^2)\in F_D\). There are now three rational points
\[
                   W=3P_0,\qquad 2L,\qquad L'.
\]
Write \(e=v_3(a)\) and \(k=v_3(A+C)\). Then \(e,k\ge1\), and \(A+C\ne0\) since \(D\) odd cannot be twice a rational cube.

**Rank test.** The points \(W,L'\) are independent modulo torsion. If the three points are dependent modulo torsion, then \(\kappa(Q)=1\), \(k<e\), and every primitive integer relation modulo torsion
\[
                       r(2L)+sW+tL'=0
\]
has \(3\nmid t,\ v_3(r)=e-k\). Thus **rank at least three is necessary** whenever \(v_3(a)=1\), or more generally \(v_3(A+C)\ge v_3(a)\). In rank two, \(3^{e-k}\) divides the index of \(\langle W,L'\rangle\) in the free quotient.

Here is a proof. Use the isogeny \(\phi:F_D\to T_D\) and descent \(\delta\) of the coupled descent note. The point \(\phi(P_0)=(dac,-d^2a^3)=M\) is rational, so \(W\) is rational since every conjugate of \(P_0\) differs by a kernel point. Moreover \(W\) cannot be divisible by three rationally. Otherwise \(M-\phi(W/3)\) would be rational 3-torsion on \(T_D\), forcing \(d=\delta(M)\) to belong to the span of \(D\). This is impossible since \(d,H\) are independent cube classes. There is no rational 3-torsion on \(F_D\) since its 3-torsion consists of flexes and \(D\) is a noncube. Consequently \(W\) is nontorsion and remains nonzero modulo three after quotient by torsion. Also \(\kappa(W)=1\) by \(\phi(W)=3M\).

Use the subgroups
\[
 \mathcal U_j=\{O\}\cup\{(x,y)\in F_D(\mathbb Q_3):v_3(x)\le-j\},
 \qquad j\ge1.
\]
For completeness, in the chart \(u=1/x,\ v=y/x\), one has \(v^3=Du^3-1\), so \(v\equiv-1\bmod 3^{3j-1}\) on \(\mathcal U_j\), including \(O=(0,-1)\) in the chart. This uses \(v_3(v^3+1)=v_3(v+1)+1\) when \(v\equiv-1\bmod3\). The line \(v=\alpha u+\beta\) through any two such points, using the tangent for a double point, has slope
\[
 \alpha=D\,\frac{u_1^2+u_1u_2+u_2^2}{v_1^2+v_1v_2+v_2^2}
   \in3^{2j-1}\mathbb Z_3 .
\]
The denominator has valuation one. Distinct points have distinct \(u\) since \(\mathbb Q_3\) has no nontrivial cube root of unity. By the cubic equation the third intersection has
\(u_3=3\alpha^2\beta/(D-\alpha^3)-u_1-u_2\). Inverting that intersection sends \(u_3\) to \(u_3/v_3\), where here \(v_3\) denotes its chart coordinate. It follows that
\[
 u(P+Q)\equiv u(P)+u(Q)\pmod{3^{4j-1}}
\]
on \(\mathcal U_j\). This proves the subgroup claim and shows that the depth \(v_3(u)\) of a nonzero point increases by exactly \(v_3(l)\) under any nonzero integer multiplier \(l\). In particular these subgroups contain no nonzero torsion.

The three depths are
\[
               W:e+1,\qquad 2L:k,\qquad L':e .                      \tag{4}
\]
Indeed \(R,C,A\) are units at three with \(C\equiv R,\ A\equiv-R\bmod3\) as proved in the coupled descent note. Thus \(X_4\) is a unit at three, giving the depth of \(L'\). For \(2L\) use the doubling formula with \(p=A,\ q=-C\). Its first coordinate is \(q(q^3+2p^3)/(q^3-p^3)\). The numerator has valuation one since \(p\equiv q\bmod3\), and the denominator has valuation \(k+1\). For \(W\) use the tripling formula with \(p=-c\theta,\ q=a\theta^2\). Its first coordinate is
\[
           \frac{p^9+6p^6q^3+3p^3q^6-q^9}{3pq(p^6+p^3q^3+q^6)} .
\]
This follows by the chord through \((p,q)\) and its double. The numerator is a unit, and \(pq\) has valuation \(e\). This proves (4).

In a primitive relation modulo torsion, all terms lie in \(\mathcal U_1\), so the relation holds exactly. Since the 2-adic reduction detects \(\kappa(L)\) and kills \(\kappa(W),\kappa(L')=\kappa(Q)\), it forces \(3\mid r\). If \(3\mid t\), then \(3\nmid s\), contradicting nondivisibility of \(W\). Thus \(3\nmid t\), and applying \(\kappa\) globally also gives \(\kappa(Q)=1\). The depths of \(sW,tL'\) are at least \(e+1\) and exactly \(e\), respectively. Their sum has depth \(e\). Hence \(r\ne0\) and \(k+v_3(r)=e\), proving all the rank claims. For the index claim, the order of \(2L\) modulo the free subgroup generated by \(W,L'\) is \(|r|\) by primitivity.

## Integer coordinates in the divisor test

For \(g=1\) use the [finite test](Dec27Reciprocal.md) and set \(G=f+pH,\ J=G^2+Gf+f^2\). In (1) take \((R,C,A)=(w,f,G)/q\). Define
\[
     U_0=w-G-f,\quad B=p c^3-w-f,\quad S=(w+G)(w+f).
\]
Then \(pJ=dq^3,\ pU_0 S=dq^3B\), and
\[
 X_4(G,f,w)=wJ-fS,\qquad Y_4(G,f,w)=G S-wJ.
\]
Consequently the same fourth point has [quadratic coordinates](Dec26MAFourthCompress.lean)
\[
         (x,y)=\frac{(w U_0-fB,\ G B-w U_0)}{p a c U_0}.
\]
For a normalized test with \(3\mid a,\ (a,c)=1,\ d^2\equiv4\bmod9\), \(U_0\) is a 3-unit. If in addition \((w,q)=1\), the [partition lemma](Dec26MAFourthSplit.lean) gives
\[
 q=q_2 q_{01},\quad (q_2,q_{01})=1,\quad q_2^3\mid U_0,\quad
 q_{01}^3\mid S,\ X_4(G,f,w),\ Y_4(G,f,w).
\]
The [numerator theorem](Dec26MANumeratorTest.lean) supplies the coprimality for a primitive match. These identities can be used without any hypotheses on the elliptic ranks.

## Further restrictions when the third twist has rank two

Keep the hypotheses of the rank test. In rank two the image of \(W\) and the image of \(L\) form a basis of \(F_D(\mathbb Q)/3F_D(\mathbb Q)\). Indeed \(W\) is nonzero there and lies in the kernel of \(\kappa\), whereas \(L\) has nontrivial class at two. As \(\kappa(L')=1\), it follows that
\[
           L'\in \mathbb Z W+3F_D(\mathbb Q)
              \ \subset\ 3F_D\bigl(\mathbb Q(\sqrt[3]d)\bigr).       \tag{5}
\]

**A stronger test on the slope.** In the [matrix criterion](Dec26MAReciprocalRanks.md#a-test-on-the-source-alone), append to the rows for primes of \(H\) the rows for every inert prime \(\ell\mid ac,\ \ell\nmid d\) with
\[
                              \ell\equiv-1\bmod 3^e.
\]
In rank two the row at two must still be outside their span. When \(e=1\) rank two is already excluded, so suppose \(e\ge2\).

To prove this, let one such prime detect \(\kappa(L)\). It is necessarily odd. If \(R\) has a pole, so do \(A,C\); they have \(A/C\equiv1\bmod\ell\) by inertness, so \(\kappa(L)\) reduces to 1. If \(R\) is zero in reduction, one of \(A,C\) vanishes and the other does not. This gives \(-\omega\) or \(-\omega^2\), both cubes since \(9\mid\ell+1\). Therefore \(R\) is a unit. When \(\ell\mid a\) we have \(A=-R\) in reduction and \(X_4=R(R^2-RC+C^2)\) is a unit by \(R^3+C^3=dc^3\). When \(\ell\mid c\) one instead has \(C=-R\) with \(X_4=R(R^2-RA+A^2)\) a unit. Thus \(L'\) reduces to \(O\), and so does \(W\) by its tripling formula.

The group \(F_D(\mathbb F_\ell)\) has order \(\ell+1\), by bijectivity of cubing and the single rational infinity point. Its 3-primary subgroup is cyclic since the only nonzero rational 3-torsion points are the two affine flexes with a coordinate zero. The line argument for \(\kappa\) works over this field because the other infinity flexes are not rational. Hence nontrivial \(\kappa(L)\) in reduction forces \(L\) to have order divisible by \(3^e\). Reducing the primitive relation of the rank test gives \(2rL=O\), impossible since \(v_3(r)=e-k<e\). This proves the extra zero rows.

**The third branch at a denominator prime.** Let \(\ell\) be a pole prime covered by [the oriented tests](Dec26MAReciprocalPrimes.md#at-a-common-pole). Use its orientation \(\omega\) and the exponent \(j\) with \(R/C\equiv-\omega^j\), \(A/C\equiv\omega\bmod\ell\). If \(j=2\), then both \(d,H\) are cubes modulo \(\ell\), since \(\kappa(Q)=1\) and \(\kappa(Q)=d^2\) locally. In rank two one must have
\[
                             \ell\equiv1\bmod9 .
\]
Indeed \((X_4,Y_4)/C^3\equiv(-3\omega,3\omega^2)\), so \(L'\) reduces to the nonidentity infinity flex \([-\omega^2:1:0]\). But (5) implies its reduction is divisible by three. For \(\gamma^3=D\) in the residue field the function
\[
             -\frac{X-\gamma Z}{Y-\gamma Z}
\]
takes cube values on such triple points. To verify just the case needed, a point tripling to this flex has order nine, and neither it nor its double is a flex. The product of the displayed function on any line through three points avoiding the two exceptional affine flexes is a cube, since the numerator and denominator lines are flex tangents. Explicitly one may evaluate the cubic restricted to the line at the intersections with the two tangents, where its values are respectively \(Y^3\) and \(X^3\) in homogeneous coordinates. Apply this to the tangent and addition lines for tripling, using that inversion swaps \(X,Y\). At the infinity flex the function equals \(\omega^2\), giving the claim.

These restrictions concern rank two. The rank of \(F_D\) is distinct from the ranks of the original twists \(F_d,F_{d^2}\), and in general may be higher.

## Allocation of prime powers in rank two

There is a quantitative consequence of the rank condition. In addition to the rank test hypotheses, use the normalized integer test with \(g=1\), so \(G,f,w,q\) are as in the integer-coordinate paragraph. Set
\[
 H_*=\prod_{\ell\mid H,\ 3\nmid v_\ell(H)}\ell^{v_\ell(H)},\qquad
 V_P=w^2-w f+f^2,\quad V_Q=w^2-wG+G^2.
\]
In rank two the following necessary bound holds, using \(q_{01}\) from the partition.
\[
                H_*^6 q_{01}^6\le576\, J V_P V_Q.                    \tag{6}
\]
In particular \(H_*^6 q^6\le576\,U_0^2 J V_P V_Q\), since \(q_2^3\mid U_0\ne0\).

Indeed \(B_1=X_4(G,f,w)/q_{01}^3,\ B_2=Y_4(G,f,w)/q_{01}^3\) are integers, and the [factorization](Dec26MAFourth.lean) gives \(B_1^2-B_1 B_2+B_2^2=J V_P V_Q/q_{01}^6\). Since \(\kappa(L')=1\), the [same conjugate-quotient argument](Dec26MAReciprocalPrimes.md#a-large-part-of-the-denominator-must-split) writes
\[
 B_1+\omega B_2=t\omega^2(i+\omega j)^3
\]
for coprime integers \(i,j\) and nonzero rational \(t\). The denominator of \(t\) divides 3. Indeed divisibility of \((i+\omega j)^3\) by a rational prime away from 3 forces both \(i,j\) divisible by that prime, using the reduced residue algebra. At three the valuation of \(i+\omega j\) at \(1-\omega\) is at most one, so the cube is not divisible by nine.

Set \(l=i+j,\ h=i-2j,\ S=l+h,\ N=i^2-ij+j^2\) and \(\tau=tN/(dac q_2^3)\). Cubing the two coordinates gives
\[
                D=-\tau^3 lhS.
\]
Consequently the Tate curve \(V(V+D)=U^3\) has the rational point
\[
               U=-\tau^2 lh,\qquad V=\tau^3 lh^2 ,
\]
whose descent class is \(h/l\). The descent dimension calculation in the rank note shows this class lies in \(\langle d,H\rangle\) in rank two. Indeed the image of \(\delta\) contains \(d,D\) and its kernel modulo three has dimension at least one since \(\kappa(L)\ne1\).

For \(\ell\mid H\) we have \(\ell\nmid 3 dac q\). The assertion on \(q\) follows since \(au,cv\) are units there and \(\Theta\equiv3(au)^2\bmod\ell\). Also \(G\equiv f\) and \(f\) is a unit since \(J=dq^3/p\) is. By the matching equation \(w^3+f^3\) is a unit. Thus \(X_4(G,f,w)\equiv -f(w^2-w f+f^2)\) is a unit, with \(Y_4\equiv-X_4\). Taking the norm shows \(t,N\) are units at \(\ell\). Exactly one of \(l,h,S\) absorbs the full \(\ell\)-part of \(H\), since their common factors divide three.

The exponent of the class \(h/l\) at \(\ell\) is \(-v_\ell(H),v_\ell(H),0\) respectively modulo three. As \(h/l\) belongs to \(\langle d,H\rangle\), all prime powers in \(H_*\) must therefore divide the **same** one of \(l,h,S\). Each has square bounded by \(4N\). This gives (6) since \(|t|\ge1/3\) and \(t^2N^3=J V_P V_Q/q_{01}^6\).

The geometric equivalence, return to three cubes and integer partition are checked by Lean. The rank and prime allocation arguments use the paper descent and standard elliptic curve group facts. They leave open the existence of a suitable incidence pair.

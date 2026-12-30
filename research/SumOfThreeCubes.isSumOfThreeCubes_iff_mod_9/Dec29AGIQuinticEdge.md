# Why a quintic section needs a cubic denominator at a level of valuation one

Suppose \(P,Q,R,D\in\mathbb Q[t]\), with no common nonconstant factor, satisfy
\[
       P^3+Q^3+R^3=tD^3,\qquad \max(\deg P,\deg Q,\deg R)=5 .
\]
Suppose at some rational \(n\) with \(v_3(n)=1\) we have \(D(n)\ne0\) and \(P/D,Q/D,R/D\) integral at three.

**Theorem.** Then \(\deg D\ge3\). In fact, if \(\deg D\le3\), we can permute the coordinates so that
\[
        \deg D=3,\qquad \deg R=4,\qquad
        P+Q=s t(1-r^3t),\qquad s,r\in\mathbb Q^\times,\quad v_3(r)=0.
\]
The [quintic family](Dec29AGIQuintic.md) attains these degrees for every integer \(n\) of valuation one, with any further prescribed finite prime exclusions. The lower bound here concerns sections of numerator degree five. It places no lower bound on the height or denominator of isolated triples.

Section 7 also excludes every smaller numerator degree. Section 8 proves a single-ball property for the integral marks of any fixed quintic section, and Section 9 computes the ball for the explicit family.

## 1. Endpoints and the norm lift

Write \(v=v_3\) with \(v(3)=1\), and assume \(\deg D\le3\). At zero and at degree five the coefficient vectors of the three numerators are nonzero rational Fermat vectors, hence permutations of \((a,-a,0)\) with \(a\ne0\), by the exponent-three Fermat theorem. For the constant vector, vanishing would also force \(t\mid D\).

The zero entries align. Here is the extension of the [polynomial endpoint argument](polynomial_flex_alignment.md) used for this step. For any pair, say \(P,Q\), the polynomial \(H=P^2-PQ+Q^2\) has constant coefficient and leading coefficient both nonzero, and
\[
                    H(P+Q)=tD^3-R^3 .
\]
Every common irreducible divisor of \(H,D\) divides \(R\), so cannot divide \(P+Q\) by primitivity. Thus its cube divides \(H\). Remove that cube and the same divisor once from \(D,R\), and repeat as in the [norm invariant](Dec29ICNSection.md). The remaining factor is coprime to the remaining denominator, so the class of \(t\) modulo that factor is a cube. Taking the algebra norm shows that \(H(0)/\operatorname{lc}H\) is a rational cube, since removing polynomial cubes does not change the cube class. Different zero entries at the two ends would give three such ratios proportional to \(1,3,1/3\), which is impossible.

Thus \(R(0)=0,\ \deg R\le4\) in a suitable order. Write
\[
 S=P+Q,\qquad U=(P-Q)/2 .
\]
We have \(S\ne0\) because \(t\) is not a cube in \(\mathbb Q(t)\). Now
\[
           S(3U^2+S^2/4)+R^3=tD^3 .                                 \tag{1}
\]
Since \(\deg U=5,\ \deg S\ge1,\ \deg(tD^3)\le10\), the first two terms must cancel at degree \(10+\deg S\). This forces \(\deg S=2,\ \deg R=4\). At zero the order of \(tD^3-R^3\) is one or at least three. Hence \(S\) has a simple zero there and \(D(0)\ne0\). At the other simple root, \(D\) cannot vanish by (1), since otherwise the right side minus \(R^3\) vanishes to order at least three. That root is therefore a nonzero rational cube, giving \(S=s t(1-r^3t)\).

Put \(\pi^2=-3,\ \theta^3=t,\ \Lambda=U+\pi S/6\). Bars denote conjugation in \(\mathbb Q(\pi)\), fixing \(\theta\). With \(N\) the cubic norm in \(\theta\), (1) says
\[
            N(D-\theta^2 R/t)=3s(1-r^3t)\Lambda\bar\Lambda.
\]
We can simultaneously choose \(G\in\mathbb Q(\pi)[\theta]\) of degree five and \(c_*,d_*\in\mathbb Q^\times\) such that
\[
\begin{aligned}
 \Lambda&=c_* N G,\qquad G(0)\in\mathbb Q^\times,\\
 D-\theta^2 R/t&=d_*(1-r\theta)G\bar G,\qquad d_*^3=3s c_*^2.          \tag{2}
\end{aligned}
\]

For detail, first remove \(g(t)=\gcd(D,R/t)\), taken monic. Its roots are nonzero and disjoint from those of \(S/t\). At each of its roots exactly one of \(\Lambda,\bar\Lambda\) vanishes. Thus \(g=g_+\bar g_+\), with \(g_+^3\mid\Lambda\); take \(g_+\) monic using the roots assigned to \(\Lambda\). Remove the two conjugate cubes from the norm identity. In the remaining primitive expression \(D_1-\theta^2R_1\), every zero \(t_0\) of its norm lifts to a **unique** root in \(\theta\). Indeed \(t_0\ne0,\ R_1(t_0)\ne0\), and \(\theta^2=D_1(t_0)/R_1(t_0)\) distinguishes the three cube roots. The multiplicity in \(\theta\) equals that in the norm, since the cubic substitution is unramified there. Assign these roots with multiplicity according to the three norm factors \(1-r^3t,\Lambda/g_+^3,\bar\Lambda/\bar g_+^3\), splitting multiplicities if needed. This is invariant over \(\mathbb Q(\pi)\) and respects conjugation by uniqueness of the lift. The first factor gives \(1-r\theta\). Normalize the polynomial for the second to have constant term one, reinsert \(g_+\) normalized at zero, and use the conjugate for the third. This proves (2), since \(N G\) has degree \(\deg_\theta G\) in \(t\) and \(\Lambda(0)=U(0)\) is rational.

## 2. The generic reduction at three

Put \(t=3K,\ n=3k\), where \(k\in\mathbb Z_3^\times\). Use the Gauss valuation in \(K\), the minimum valuation of the coefficients. Scale the four polynomials by a common power of three to make the minimum for the numerators zero. Then \(v(D)\ge0\) by the equation. The reductions of the three numerators sum to zero by characteristic three and satisfy
\[
                    \bar P\bar Q\bar R= K\bar D^3
\]
by the identity for the sum of three cubes after dividing by three. In this paragraph bars indicate reduction.

In fact \(\bar D=0\). Otherwise remove a common gcd of the three reduced numerators, which necessarily also divides \(\bar D\) by the displayed product. The resulting three polynomials are pairwise coprime since their sum is zero. Their product is \(K\) times a cube, so two are cubes and the other is \(K\) times a cube. Differentiating their sum gives a contradiction.

At the mark \(K=k\), all numerators have valuation at least one. In particular \(S(k)\) does. The two terms of \(S(3K)\) have different coefficient valuations, as \(1+3v(r)\ne0\). Thus \(v(S)=v(S(k))=:m>0\). Consequently \(P,Q\) are opposite and nonzero on reduction, \(v(U)=0,\ v(R)\ge1\). Equation (1) gives
\[
             m+1=\min(1+3v(D),3v(R)).
\]
The alternatives are distinct. Thus \(m=3p\) or \(m=3p-1\), with \(p\ge1\). At the mark all three affine coordinates have the same nonzero residue modulo three by the cubes modulo nine. Hence \(v(D(k))=m\), \(v(U(k))\ge m+1\), and
\[
                         v(\Lambda(k))=m-\tfrac12.                  \tag{3}
\]
Here and below evaluation at \(k\) means substitution \(t=3k\).

In \(\mathbb Q_3(K,\pi,\theta)\) use \(v(\pi)=1/2,\ v(\theta)=1/3\). The six basis monomials \(\theta^i\pi^j\) with \(0\le i<3,\ 0\le j<2\) have distinct fractional valuations, so a sum has valuation the minimum of the six component valuations. The same rule holds at \(K=k\). Each conjugate in the cubic norm preserves the valuation, so \(v(NG)=3v(G)\).

Since \(v(\Lambda)=0\), (2) forces \(v(G)\in\tfrac13\mathbb Z\). Write
\[
 G=3^w\theta^j G_0,\quad w\in\mathbb Z,\quad j\in\{0,1,2\},\quad
 G_0=a+b\theta+c\theta^2+\pi(d+e\theta+f\theta^2),\qquad v(G_0)=0 .
\]
Thus \(\Lambda=\eta K^j NG_0\) for a rational three-adic unit \(\eta\). Each coefficient of \(G_0\) is a Laurent polynomial in \(K\) over \(\mathbb Q\). In particular \(a,d\) are affine polynomials, coming from the degrees \(j,j+3\) of \(G\). The valuation rule gives \(v(a)=0\), and all six coefficients are integral except possibly \(v(f)=-1\).

This exception cannot occur. Write \(G_0=A+\theta B+\theta^2 C/\pi\) with \(A,B,C\) integral over the valuation ring in \(K\) after adjoining \(\pi\). The norm reduces modulo \(\pi^2\) to
\[
            NG_0\equiv A^3+\pi K^2 C^3\pmod{\pi^2}.
\]
Indeed the other terms are \(-\pi^2KB^3-\pi^3KABC\). The first cube is real modulo \(\pi^2\), meaning that it is congruent to an element without \(\pi\). So is \(\Lambda/(\eta K^j)\), since \(m\ge2\). Thus \(C\equiv0\bmod\pi\), proving that \(f\) is integral. In particular the reduction of \(U\) is
\[
                   \widetilde U=\tilde\eta K^j\tilde a^3 .          \tag{4}
\]
By (3), \(a(k)\) vanishes on reduction. Thus \(\tilde a\) is a linear polynomial with nonzero slope and nonzero constant coefficient.

Put \(\ell=1\) if \(v(r)\ge0\) and \(\ell=2\) otherwise, so the reduction of \(3^{-m}S\) is a nonzero multiple of \(K^\ell\). By reducing (1) at its minimum valuation, and comparing orders at \(K=0\) modulo three in view of (4), we get
\[
       j=\ell\ \text{when }m=3p-1,\qquad
       j=\ell-1\ \text{when }m=3p.                                  \tag{5}
\]
Indeed the order of the leading part of \(S U^2\) is \(\ell+2j\). This must be zero modulo three when the cube of \(R\) supplies the leading term, and one modulo three when \(3KD^3\) does.

## 3. The first rescaling

In the remaining argument set
\[
                K=k+3^{p-1}Y,\qquad G'=G_0/3^{p-1}.
\]
All six Laurent coefficient functions of \(G_0\), after substitution and this division, are integral for the Gauss valuation in \(Y\). Indeed, at \(k\) we have
\[
       v(G_0(k))=(m-1/2)/3=
       \begin{cases}p-1/2&m=3p-1,\\p-1/6&m=3p.\end{cases}
\]
The valuation rule gives divisibility by \(3^{p-1}\) for every coefficient there, except possibly the coefficient of \(\pi\theta^2\) in the first case. In that case the lower bound for \(v(f(k))\) is \(\lceil p-1/2-7/6\rceil=p-1\) as well. The difference of each integral Laurent polynomial and its value at \(k\) is divisible by \(3^{p-1}\) after the substitution, since \(K\) and \(k\) both have valuation zero.

Let \(J(G')\) be the coefficient of \(3\pi\) in \(NG'\), as given in [the norm formulas](Dec29AGIQuintic.md#1-the-identity). Then
\[
                  18\eta K^j 3^{3p-3} J(G')= S.                     \tag{6}
\]
In the case \(m=3p-1\), this gives a nonzero **constant** reduction for \(J(G')\) by (5), even when \(p=1\). But only the first two terms of the formula for \(J\) survive modulo three, so its reduction is
\[
                 (\lambda Y)^2(\mu+\nu Y)-(\mu+\nu Y)^3
\]
where \(\lambda\ne0\) is the slope in (4), and \(\mu\ne0\) because the unique leading component at the mark is \(\pi d\). The quadratic coefficient is nonzero, a contradiction.

We are left with \(m=3p\). The unique leading component of \(G_0(k)\) is then \(\pi\theta e(k)\). In \(G'\) at the mark, the coefficients of \(1,\theta,\theta^2,\pi\) are all divisible by three, and the coefficient of \(\pi\theta\) is a unit.

## 4. Leading coefficients and the scale of the second root

For this paragraph use the original polynomial \(G/3^w=\theta^j G_0\) in \(\theta\), writing its six coefficients as affine polynomials in \(K\). We can multiply it by a cube root of unity to make the coefficient of \(\theta^5\) real. Indeed its cube is the leading coefficient of the norm, which is real by \(\Lambda=c_*NG\) since \(S\) has degree two. Any such nonzero coefficient in \(\mathbb Q(\pi)\) is a real rational times a cube root of unity. This rotation preserves the norm and the product with the conjugate. Write \(a_1,b_1,c_1,d_1,e_1,f_1\) for the six slopes after rotation, in the order used for \(G_0\). Thus \(f_1=0,\ c_1\ne0\).

The coefficient of \(\theta\) in \((1-r\theta)(G/3^w)(\bar G/3^w)\) is zero by (2). In the notation of the norm formulas it is \(W_1-rW_0\). Its coefficient of \(K^3\) gives
\[
                    3c_1(c_1-2r b_1)=0,\qquad c_1=2r b_1 .        \tag{7}
\]
If \(v(r)<0\), then \(j=1\) by (5). Before rotation, the coefficient of \(\theta\) of \(\theta G_0\) is \(a+\pi d\), and that of \(\theta^2\) is \(b+\pi e\). Thus \(b_1\) is a unit by (4), even after rotation, since a cube root of unity is \(1\) or \((-1\pm\pi)/2\) and all coefficients are integral. But \(c_1\) is integral too, contradicting (7).

We now have \(j=0,\ v(r)\ge0\). In particular all six coefficients of \(G_0\) are affine polynomials in \(K\), with integral coefficients, and the original unrotated \(d\) vanishes at zero by (2).

## 5. Excluding a nonunit integral scale

Suppose \(v(r)>0\). Revert to the unrotated \(G_0\). Formula (7) shows that both slopes of \(c,f\) are divisible by three, since rotation and its inverse are integral and \(b_1\) is integral. In the unrotated \(W_1=rW_0\) the reduction is \(2\tilde a\tilde b=0\), so \(b\) also has both coefficients divisible by three.

Absorb \(3^w\) in the two scalar constants of (2), now writing
\[
 \Lambda=\eta NG_0,\qquad
 D-\theta^2 R/t=\xi(1-r\theta)G_0\bar G_0,\qquad \xi^3=3s\eta^2.
\]
Since \(v(s)=3p-1,\ v(\eta)=0\), we have \(v(\xi)=p\). Put \(h=\xi/(3^p\eta)\), a unit. Then (6) gives
\[
 \frac{J(G')}{t}=\frac{h^3}2(1-r^3t).                              \tag{8}
\]
At the mark write the six coefficients of \(G'\) as \(3A,3B,3C,3D_0,E,F_0\), with \(E\) a unit. Reducing (8) modulo nine gives
\[
                   -E^3-3k F_0^3\equiv h^3/2\bmod9.
\]
First \(h\equiv E\bmod3\), so \(h^3\equiv E^3\bmod9\). Dividing the resulting congruence by three yields \(E^3+2k F_0^3\equiv0\bmod3\), hence \(k E F_0\equiv1\bmod3\).

At the mark \(W_0(G')-rtW_2(G')=D(k)/(\xi 3^{2p-2})\) has valuation exactly two. Here \(W_2(G')\) is divisible by three. Thus
\[
         0\ne (W_0(G')-rtW_2(G'))/9
                        \equiv A^2+2k E F_0\pmod3 ,
\]
where the inequality denotes nonvanishing in the residue field. This forces \(A\equiv0\bmod3\). Also
\[
       0\equiv (W_1(G')-rW_0(G'))/9
                       \equiv 2 D_0 E+k F_0^2\pmod3 ,
\]
forcing \(D_0\) to be a unit.

Return to the \(Y\) variable of Section 3. The coefficient of \(\pi\) in \(G'\) is \(3u K\) for some unit \(u\), since \(d(0)=0\) and \(D_0\) is a unit. The coefficients of \(\theta,\theta^2\) in \(G'\) both reduce to zero. In fact their constants at \(Y=0\) vanish modulo three by the mark conditions, and their slopes are precisely the slopes of \(b,c\) before rescaling, already shown divisible by three. Consequently reduction of the left side of (8) gives
\[
                     \tilde u(\lambda Y)^2-(\tilde E+\gamma Y)^3
\]
for some \(\gamma\in\mathbb F_3\), where \(\lambda\ne0\) is as in Section 3. Its quadratic coefficient is nonzero, whereas the right side is constant on reduction. This contradiction proves \(v(r)=0\).

## 6. The denominator

Now use the rotated form of Section 4, with \(j=0\). By (4) the slope \(a_1\) is a unit, including after the rotation. Reducing \(W_1=rW_0\) modulo three gives \(2\tilde b=\tilde r\tilde a\) for the rotated coefficients, so \(b_1\) is a unit as well. The coefficient of \(K^3\) in \(W_0-rtW_2\), after using (7), is
\[
                       3r\big(3(b_1^2-e_1^2)-4r a_1 b_1\big).
\]
This is nonzero, since the parenthesis is a unit. By (2) this proves \(\deg D=3\), completing the proof.

[Dec29AGIQuinticEdge.lean](Dec29AGIQuinticEdge.lean) verifies coefficient identities for the norm, the two quadratic contradictions, the four mark calculations, the residue implications and the leading terms used in (7) and Section 6. Its first 15 axiom checks use only propext, Classical.choice and Quot.sound. The endpoint argument, simultaneous norm lift, valuation arguments and the deduction of the theorem remain on paper.

## 7. The same proof also gives the numerator lower bound

For completeness, here is a degree argument by this norm method covering all numerator degrees \(b_*\le4\), **without any additional denominator restriction**. No such section can be integral at a mark of valuation one. Thus the [quintic family](Dec29AGIQuintic.md) minimizes the numerator degree, and then the denominator degree at this minimum.

The degree comparison in the original equation gives \(\deg D\le b_*-1\). The endpoint proof of Section 1 applies unchanged. We have
\[
   2b_*+\deg S\le\max(3b_*-3,1+3\deg D),\qquad \deg S\ge1.
\]
Hence \(b_*\ge3\). If \(b_*=3\), necessarily \(\deg S=1\). If \(b_*=4\), then \(\deg S\le2\). For degree one put \(r=0\), so \(S=s t\). For degree two the same simple-root argument gives the previous form. The norm lift (2) applies with \(\deg_\theta G=b_*\), taking the first factor to be \(1\) if \(r=0\).

Sections 2 and 3 still apply with \(\ell=1\) when \(r=0\). The components \(a,d\) are still of degree at most one. If \(a\) is constant this is already impossible by (4) and the vanishing of \(\tilde a\) at the mark. Thus \(m=3p\). We treat the two possibilities in (5).

### 7.1. Integral \(r\), including zero

Here \(j=0\). Keep the unrotated coefficients of \(G_0\), so \(d(0)=0\). The degree bound implies that \(c,f\) are constant, and \(W_1=rW_0\) implies \(2\tilde b=\tilde r\tilde a\). The identities up to (8) hold for any such \(r\).

At the mark use \(3A,3B,3C,3D_0,E,F_0\) for the coefficients of \(G'\) as before. Modulo nine, (8) gives
\[
           2E^3+6k F_0^3 + h^3-3k r^3 h^3\equiv0 .
\]
Thus \(E\equiv h\bmod3\). Their cubes agree modulo nine. After dividing by three and reducing we get
\[
                       k(F_0+rE)=E\quad\text{in }\mathbb F_3.
\]
Consequently the reduction of \((W_0(G')-rtW_2(G'))/9\) is
\(A^2+2kEF_0-rkE^2=A^2-1\). It is nonzero as in Section 5, so \(A=0\) on reduction. The reduction of \((W_1(G')-rW_0(G'))/9\) gives
\(2D_0E+kF_0^2-2rkEF_0=0\), hence \(D_0=F_0\) in \(\mathbb F_3\).

Write \(d/3^{p-1}=3uK\), so \(uk=D_0\), allowing \(u=0\). In the \(Y\)-variable the six coefficients of \(G'\) reduce to
\[
       \lambda Y,\quad -\tilde r\lambda Y,\quad 0,\quad
       0,\quad \tilde E+\gamma Y,\quad \tilde F_0.
\]
For the second entry, the constant coefficient in \(Y\) vanishes modulo three by the mark, and the slope is that of \(b\), namely \(\tilde r\lambda/2\) modulo three. For the third and sixth entries use constancy. The fourth entry, after dividing by \(t\), gives \(u\). Hence the coefficient of \(Y^2\) in the reduction of \(J(G')/t\) equals
\[
         \lambda^2(k F_0+r^2 E+r F_0)=\lambda^2 E\ne0
                                \quad\text{in }\mathbb F_3 ,
\]
using \(k(F_0+rE)=E\). This contradicts the constant reduction in (8).

### 7.2. Negative valuation of \(r\)

Now \(j=1\), so \(b_*=4\) is forced by the nonzero slope of \(\tilde a\). The original leading coefficient of \(G\) has real cube as in Section 4. Rotate it to be real by multiplying by a cube root of unity, still denoting the normalized polynomial by \(G_0\). We have
\[
\begin{aligned}
 a&=a_0+a_1K,\qquad d\text{ constant},\qquad b,e\text{ constant},\\
 c&=c_0+c_{-1}/K,\qquad f=f_0+f_{-1}/K.
\end{aligned}
\]
Indeed the coefficient in degrees \(1,4\) of \(G\) supplies \(a+\pi d\), and the degree four coefficient is now real. The degree zero coefficient was real nonzero before rotation. Therefore \(c_{-1}\ne0\) and \(f_{-1}=\epsilon c_{-1}\) with \(\epsilon\in\{0,\pm1\}\). All the valuation conclusions, in particular the unit slope of \(a\), persist since the rotation does not change either norm.

Put \(q=-1/(3r)\), integral at three. Equation (2) becomes
\[
 D-\theta^2 R/t=\xi' K(1+q\theta^2/K)G_0\bar G_0,\qquad
          (\xi')^3=-9s r^3\eta^2,\qquad v(\xi')=p .
\]
This follows from \(\theta^2(1-r\theta)=-3rK(1+q\theta^2/K)\) and \(\Lambda=\eta K NG_0\). Thus
\[
         W_1+3q W_2=0,\qquad
         J(G')/t=(h^3/2)(1+9q^3/K),\qquad h=\xi'/(3^p\eta).
\]
Here the first relation holds for \(G_0\) and \(G'\).

At the mark use the same notation as in Section 7.1. As in Section 5 we have \(k E F_0=1\) on reduction. The quantity \(W_0(G')+3qW_1(G')\) has valuation two because it is \(D(k)/(\xi' k 3^{2p-2})\). As \(W_1(G')\) has valuation at least two, this forces \(A=0\) on reduction. The first displayed coefficient relation now gives
\[
                 2D_0 E+k F_0^2+q E^2=0,\qquad D_0=(k+q)E
                                         \quad\text{in }\mathbb F_3 .
\]
In the \(Y\)-variable, \(c/3^{p-1}\) reduces to \(\tilde c_0 Y/\tilde K\), because \(Kc=k c(k)+c_0(K-k)\) and \(v(c(k))\ge p\). Here \(\tilde K\) is the reduction after substitution, nonzero even for \(p=1\). The coefficients \(b,e\) are constant, and \(d/3^{p-1}=3D_0\) is constant as well. Reducing \(J(G')/t\) gives
\[
           (\lambda^2 D_0-\lambda c_0 E)Y^2/\tilde K-E^3
                                  \quad\text{over }\mathbb F_3(Y).
\]
This is constant only if \(\lambda D_0=c_0 E\).

On the other hand, take the coefficient of \(K^{-1}\) in \(W_1(G_0)+3qW_2(G_0)=0\). It is
\[
             3c_{-1}\big((1+3\epsilon^2)c_{-1}
                                  +2q a_0+6q d\epsilon\big).
\]
Division by \(3c_{-1}\) and reduction give \(c_{-1}=q a_0\) in \(\mathbb F_3\). Since \(a(k),c(k)\) both vanish on reduction, this says \(c_0=q\lambda\). Thus \(\lambda(k+q)E=q\lambda E\), impossible because \(k,\lambda,E\) are nonzero. This completes the lower bound.

Eight additional checks in [the Lean file](Dec29AGIQuinticEdge.lean) cover the residue implications and the two Laurent identities used in Section 7. The conclusion about degrees is a paper theorem.

## 8. The entire set of good marks on a fixed quintic section

There is a further restriction, valid even when the denominator has degree four. For a fixed primitive rational section of numerator degree five, the set of \(n\in\mathbb Q_3\) with \(v(n)=1\) where it is defined and integral is either empty or **one ball**
\[
                       n_0+3^{p+2}\mathbb Z_3,\qquad p\ge1.           \tag{9}
\]
In particular at least six fixed sections of numerator degree at most five are necessary to cover all integer marks of valuation one. The exponent \(p\) depends on the section. Here is a proof including the change needed for degree four denominators.

By the degree comparison \(\deg D\le4,\ \deg S\le3\). The alignment argument still applies. In the generalization of (2) replace \(1-r\theta\) by a nonzero \(F\in\mathbb Q[\theta]\) of degree at most two, with \(S=s t N F\). In fact for every nonzero root of \(S/t\), the denominator cannot vanish there, since the multiplicity in \(S/t\) is at most two. This gives the same unique lift as in Section 1. At zero the order of \(S\) is either one or three by (1). In the latter case \(D(0)=0\) and \(R/t\) is nonzero at zero by (1), so a factor \(\theta^2\) occurs in \(D-\theta^2 R/t\). Assign that factor to \(F\). These are all the modifications in the norm lift.

Normalize \(F\) as
\[
      F=\rho\theta^i F_0,\qquad F_0=1+\alpha\theta+\beta\theta^2,
             \quad i\in\{0,1,2\},\quad \rho\in\mathbb Q^\times ,
\]
by dividing out the unique term of minimum Gauss valuation in \(F\). Such a term is unique by the distinct fractional valuations. Then \(\alpha,\beta\) are integral Laurent polynomials in \(K\), since the other two terms of \(F_0\) have positive valuation and their fractional parts are \(1/3,2/3\). Thus \(NF_0\) reduces to one, also upon evaluation at every unit \(k\). Consequently \(v(S(k))=v(S)=m\) for every unit, and the reduction of \(3^{-m}S\) is proportional to \(K^{i+1}\). In Sections 2 and 3 replace \(\ell\) by \(i+1\), allowing \(\ell=3\), and take the representative of \(j\) modulo three in (5). The first alternative \(m=3p-1\) is already impossible if \(j\ne0\) or \(\ell\ne3\), by exactly the same proof.

For the one additional possibility \(m=3p-1,\ \ell=3,\ j=0\), (6) reduces to a nonzero scalar times \(\tilde K^3\). This has no quadratic term in \(Y\), also when \(p=1\). Thus the same quadratic coefficient contradiction applies here too. In all cases a good mark forces
\[
                   m=3p,\quad j=i,\quad p\ge1 .
\]
With \(\Lambda=\eta K^i NG_0\), the norm relations now read
\[
\begin{aligned}
 D-\theta^2 R/t&=\xi K^i F_0 G_0\bar G_0,
            & \xi^3&=3s\rho^3 3^i\eta^2,\qquad v(\xi)=p,\\
 J(G')/t&=(h^3/2)NF_0,
            & h&=\xi/(3^p\eta).
\end{aligned}
\]
The first relation follows by multiplying the three powers of \(\theta^i\) in \(FG\bar G\), and the second follows from (6).

At any good mark \(k\), write \(G'(k)\) as in Section 5 with its sixth coefficient denoted by \(F_*\) to avoid conflict with \(F_0\). Since \(NF_0\equiv1+3k\alpha^3\bmod9\), the same argument as in Section 7.1 gives
\(k(F_*-\alpha E)=E\) in the residue field. The term of degree zero in the \(\theta\)-basis of \(F_0G'\bar G'\) is
\[
              W_0+3k\alpha W_2+3k\beta W_1
\]
at the mark. It has valuation two, and after division by nine its reduction is \(A^2+2k E F_*+k\alpha E^2=A^2-1\), since \(W_1\) is divisible by nine. Thus \(A\) vanishes modulo three, giving \(a(k)\equiv0\bmod 3^{p+1}\). By (4) the affine polynomial \(a\) has unit slope, so this determines exactly one residue class of \(k\bmod3^{p+1}\).

Conversely suppose \(k_0\) is good and \(k\equiv k_0\bmod3^{p+1}\). The six coefficients of \(G_0/3^{p-1}\) at \(k\) differ from those at \(k_0\) by multiples of nine, because their unscaled expressions are integral Laurent polynomials and both arguments are units. The preceding nonzero reduction after division by nine therefore persists, proving \(v(D(k))=3p\). Also \(v(G_0(k))=p-1/6\) still holds, so \(\Lambda(k)\) has valuation \(3p-1/2\). Its real part \(U(k)\), of integral valuation or zero, has valuation at least \(3p\). The two numerators \(P,Q\) therefore have valuation at least \(3p\), and the cubic equation gives the same bound for \(R\). Thus \(k\) is good. Multiplication by three gives (9), and the six residue classes of integers of valuation one modulo 27 prove the covering bound. This last argument is on paper.

## 9. Explicit balls for the quintic family

For the particular [family](Dec29AGIQuintic.md#1-the-identity), use its notation, so \(x=y^3\) and \(X,Y,Z,Q\) are the unreduced four polynomials there. For rational \(y\) and \(t=3k,\ v(k)=0\), one has
\[
\begin{aligned}
  &Q(y,t)\ne0\text{ and }(X/Q,Y/Q,Z/Q)\text{ integral at three}\\
  &\qquad\Longleftrightarrow\qquad
      y\equiv-1\bmod3,\qquad y^3\equiv5(t+4)\bmod81 .                 \tag{10}
\end{aligned}
\]
In particular each nonempty mark ball in this unscaled chart has modulus 81. Upon permitting a sign change of the level, the congruence gives a direct rule for choosing the mark.

Suppose the left side holds and put \(h_0=v(H)\). The pair sum is \(72H^3 t(1-t)\) before division by \(Q\). Its affine value is a unit, so \(v(Q)=3h_0+3\). Also \(v(P)\ge3h_0+3\) by the difference of the two numerators. Thus \(N G=P+3\pi J\), with \(J=4H^3t(1-t)\), has valuation \(3h_0+5/2\). The six distinct fractional valuations in \(G\) imply
\[
                         v(a)\ge h_0+1 .                            \tag{11}
\]
If \(v(y)>0\) then \(a\) is a unit and \(h_0>0\). If \(v(y)<0\), then \(v(a)=12v(y)\) and \(h_0=2+10v(y)\). Both contradict (11).

For \(y\equiv1\bmod3\) write \(x=1+9w\). The case \(w=0\) makes \(H=0\), so assume \(w\ne0\). We have \(h_0=7+v(w)\) and
\[
  a=729(-36w^4+148w^3-138w^2-36w-2)
                      +2187kw(9w+1)(4w^2-9w-3).
\]
Unless \(w\equiv-1\bmod3\) the first parenthesis is a unit. If \(w\equiv-1\bmod3\) it vanishes modulo nine and the second term has valuation seven. Either way (11) is impossible.

It remains to analyze \(y\equiv-1\bmod3\). Write \(x=-1+9w\), so \(h_0=2\), and expand
\[
          a\equiv 3(9wk-12w+5k+7)\pmod{81}.
\]
Condition (11) gives \(v(a)\ge3\), hence \(k\equiv1\bmod3\). Also \(v(d)\ge4,\ v(e)=2,\ v(f)=3\), and \(a=2b-3d,\ c=2b-81x(x^2-26x-2)\), so \(v(b),v(c)\ge3\). If \(v(a)=3\) then \(W_0/3^6\equiv1\) and \(tW_2/3^6\equiv k\equiv1\bmod3\). Thus \(v(Q)>9\), impossible. Consequently \(v(a)\ge4\). Since \(k\equiv1\bmod3\), the last expansion reads \(a\equiv 5(t+4)-x\bmod81\), giving (10).

Conversely the two congruences force \(k\equiv1\bmod3\) and \(v(a)\ge4\). Then \(v(b),v(c)\ge4\), and the same valuations for \(d,e,f\) give \(v(W_0)\ge7,\ v(W_2)=5\), so \(v(Q)=9\). The leading component of \(G\) is \(\pi\theta e\) of valuation \(17/6\), hence \(v(P)\ge9\) by the norm and the integrality of \(v(P)\) when finite. The formulas for \(X,Y,Z\) now give valuations at least nine.

For any \(t\equiv3\bmod9\), \(5(t+4)\equiv-1\bmod9\), so an appropriate \(y\) is always available. Indeed \(y=-1+3u\) gives \(y^3=-1+9(u-3u^2+3u^3)\), and the function in parentheses is bijective modulo nine, since any difference factors as \(u-v\) times a unit. The other sign is handled by negating \(t\) and all three affine coordinates. [Dec29AGIQuinticBall.lean](Dec29AGIQuinticBall.lean) checks the five integral coefficient identities behind these congruences.

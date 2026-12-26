# Removing exactly one power of three on each fixed level

Assume that a negative global root number implies positive Mordell–Weil rank for the elliptic curves over the rationals below. For every nonzero integer \(n\) there are infinitely many pairs of rational triples \(P,Q\) of cube sum \(n\) such that their least positive common denominators satisfy
\[
                    D(P)=3D(Q).
\]
Every sufficiently large integer occurs as the exponent of three in \(D(Q)\). Every other denominator prime has identical valuation in the two triples. The rank implication follows from the rank equality stated in the December 19 OpenAI Math family 386 together with the elliptic-curve functional equation. Here this is an external mathematical input on a different Lean toolchain. The catalogue kernel checks the arithmetic certificates, including the global support of the coefficient factors. The elliptic-curve and analytic arguments below are paper deductions. [External rank statement](https://github.com/openai/math/blob/main/lean/docs/386.md) · [Lean arithmetic certificates](Dec26DescentThreeSwitch.lean)

## The four planes and signs

For a row of integers \((i,j,c)\) with \(c>0\), let \(J=j/c\), \(I=i/c\). The equation \(J^3-I^3=182\) gives \(3^6+4I^3=1+4J^3\). On the new plane put \(s=x+y,\ w=x-y,\ z=Js\). On the old plane take pair sum \(9s\), difference \(w/3\), and last coordinate \(Is\). Both have the same cube sum. The four rows are

| row | \(i\) | \(j\) | \(c\) |
|---|---:|---:|---:|
| A | −11 | 5 | 2 |
| B | −103 | −101 | 7 |
| C | −1829075988519217 | −63165644387119 | 322751787945963 |
| D | 33230375 | 38890151 | 4953732 |

They have \(\gcd(i,3c)=\gcd(j,c)=1\), including the two rows where \(3\mid c\). The prime-switch lattice result therefore gives \(D(Q)=D(P)/\gcd(3,D(P))\) on every rational old mark of integral level. To see the ramified case, scale a mark whose denominator is divisible by three to have denominator three. If its numerators are \(A,B,C\), the plane identity is \(9cC=i(A+B)\). Hence \(3\mid A+B\), then \(3\mid C\) by its cube sum, then \(27c\mid A+B\). The new pair sum is \((A+B)/27\), its difference is \(A-B\), and its third coordinate is \(j(A+B)/(27c)\). These are integral with matching parity for the first two. The inverse takes an integral new point to a point of denominator dividing three. Away from three the pair-coordinate transformation is integral invertible, and the third-coordinate denominators agree when a prime divides \(c\). [General terminal theorem](RadialOppositeSwitchPair.lean)

The new plane has Weierstrass model \(E_{r,n}:Y^2=X^3+b_rn^2\) with \(b_r=-432(c^3+4j^3)c^3\). Before scaling by \(c\) the isomorphism is \(X=12n/s,\ Y=3Xw\). Write \(\lvert b_r\rvert=2^a3^bhS\). In the table, \(u_2=b_r/2^a\bmod4\), \(u_3=b_r/3^b\bmod9\), and \(S>0\) has only primes \(1\bmod3\). The checked \(t^2+t+1=0\bmod S\) witnesses for all four integers \(S\) prove the support assertion by multiplicative order.

| row | \(a,u_2\) | \(b,u_3\) | \(h\) | \(S\bmod4\) |
|---|---|---|---:|---:|
| A | 9,3 | 3,1 | 1 | 3 |
| B | 4,1 | 3,1 | 1 | 3 |
| C | 4,1 | 6,8 | \(17^3\,71\) | 1 |
| D | 12,3 | 6,8 | \(17^3\,71\) | 3 |

Within either pair, the local signs at three are identical because the two rows have matching valuation and matching unit modulo nine after multiplication by \(n^2\). The real signs are equal. The common inert factor \(h\) cancels in the comparison, including when \(n\) is divisible by 17 or 71. At a prime \(p>3\) split in the Eisenstein field, the local root number is \(({-1}/p)^{v_p(b_r n^2)}\), so the contribution from the split support equals \(({-1}/S)\), independent of \(n\). All other tame factors cancel. At two the local sign is −1 if the valuation is 0 or 2 modulo 6, or if the odd part is 3 modulo 4, and is +1 otherwise. Hence for \(v_2(n)=0\bmod3\) the dyadic signs of A,B are opposite while the tame products agree. For \(v_2(n)=1,2\bmod3\), the dyadic signs of C,D are both negative while the tame products are opposite. There is always a negative global sign. [Várilly-Alvarado, Lemma 4.1 and Propositions 4.3–4.4](https://arxiv.org/pdf/0911.3881#page=9)

A nontorsion point on the selected row has nonzero multiples in an arbitrarily deep logarithm neighborhood of infinity at three. In the unscaled short model with local parameter \(t=-X/Y\), its valuations there are \(v_3(X)=-2v_3(t)\), \(w=-1/(3t)\), \(v_3(s)=v_3(12n)+2v_3(t)\). The valuation formula for \(X\) holds for sufficiently deep \(t\) even when the unscaled coefficient has a denominator. At large depth, \(s,Js,Is\) are all integral. Thus \(w\) gives the pole order of the new mark and \(w/3\) gives the old order. Successive triplings raise \(v_3(t)\) by precisely one in this neighborhood. [Formal group and earlier switches](radial_switch_rank_density.md)

## Why the last power is different

Suppose \(n=3,6\bmod9\). Any two rational rank-two linear maps on a binary parameter space whose coordinate cube sums are the same nondegenerate homogeneous cubic \(F\) with a rational projective zero preserve three-integrality on their affine \(F=n\) fibers. Thus the above result, and every homogeneous linear switch with a rational boundary point, cannot delete the last factor of three at a hard level.

Indeed, at a rational zero of \(F\), each image is, up to permutation, \((g,-g,0)\), \(g\ne0\), by Fermat’s theorem for exponent three. In each set of forms the pair sum and the third coordinate are multiples of the same linear parameter. The pair sum is nonzero since otherwise \(F\) is a pure cube. Taking the new sum \(s\) and difference \(w\) as parameters is invertible. Express the old sum as \(r s\), its difference as \(h w+k s\), and the two third coordinates as \(I s,J s\). Equality of the \(s w^2,s^2w\) coefficients gives \(r h^2=1,k=0\). With \(u=1/h\), the remaining coefficient equation is \(u^6+4I^3=1+4J^3\).

If the new point is integral at three and of hard level, all three coordinates are units of the same sign modulo three. Thus \(s,J\) are units, \(J=-1\bmod3\), and \(1+4J^3=6\bmod9\). If \(v_3(u)>0\), then \(I\) is integral but \(4I^3=6\bmod9\) has no solution. If \(v_3(u)<0\), dividing the same identity by \(u^6\) shows \(I/u^2\) is integral and \(1+4(I/u^2)^3=0\bmod9\), also impossible. Thus \(u\) is a unit and \(I\) is integral. The old triple is three-integral as well. Reversing the roles gives the converse. Binary cubics without rational boundary, nonlinear changes, and other plane sections remain available. For the four rows, every strict transition on a hard level has \(9\mid D(P)\).

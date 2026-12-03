# Strict descent at a prescribed mark of the binary cubic

Let \(n\) be cubefree and \(n\equiv\pm3\bmod9\). On the fixed plane cubic
\[
 B_n:\quad r^3-4s^3=nf^3
\]
take a rational point represented by primitive integers with \(f>0\). The cubic-field construction gives an ordinary rational triple of level \(n\), the third coordinate being \(-r/f\). Let \(D(P)\) be its reduced common denominator. The tangent residual \(T(P)\) on \(B_n\) satisfies
\[
                          D(T(P))>D(P)
\]
at **every** such \(P\). Consequently a predecessor gives a strict descent at an individually prescribed mark, and a rational-root test determines exactly when that step is possible. There are arbitrarily long finite descending chains on every such fixed \(n\) for which \(B_n(\mathbf Q)\) is nonempty. This leaves an initial binary mark and a final integral triple to be found for a general given level. For example, \(7\mid n\) at a cubefree level precludes any primitive binary mark, because \(4\) is a noncube modulo seven. [Trace formulas](pure_cubic_opposite_labels.md)

## A test for the initial mark at a prescribed target

On the rational elliptic curve \(E'_{4n}: Y^2+4nY=X^3\), the usual three-isogeny descent map is \(\delta(P)=[-Y]\in\mathbf Q^\times/\mathbf Q^{\times3}\) away from \(X=0\) and the origin. Then
\[
                B_n(\mathbf Q)\ne\varnothing
          \quad\Longleftrightarrow\quad
                [4]\in\delta(E'_{4n}(\mathbf Q)).
\]
Indeed write \(v=r/f,\ c=s/f\) and take \((X,Y)=(4vc,-4v^3)\). In reverse, put \(v=\sqrt[3]{-Y/4}\in\mathbf Q\) and \(c=X/(4v)\); the Weierstrass equation gives \(v^3-4c^3=n\). The exceptional descent values at the origin and \(X=0\) are \(1,[4n]^{\pm1}\). None is \([4]\) because \(v_3(n)=1\) and \(4\) is not a cube. The criterion is a finite computation in cube classes if a set of generators of \(E'_{4n}(\mathbf Q)/3E'_{4n}(\mathbf Q)\) is available. A combination attaining class \([4]\) supplies the actual binary mark. Computing a three-Selmer group gives a necessary condition only. [Cohen and Pazuki, elementary three-isogeny descent](https://arxiv.org/abs/0903.4963)

## Exact denominator

One has \(\gcd(r,s)=\gcd(rs,f)=1\). A common prime of \(r,s\) would divide \(n\) to exponent at least three. A prime dividing \(f\) cannot divide \(rs\), except possibly two. In fact \(f\) cannot be even, since even \(r\) and odd \(s\) give valuation two on the left and odd \(r\) gives valuation zero. Reduction modulo nine excludes \(3\mid f\) and shows \(r\equiv s\ne0\bmod3\). None of \(r,s,f\) vanish.

Set \(Q=r^6-2r^3s^3+4s^6\), \(b=1\) if \(r\) is even and \(b=0\) otherwise. Then exactly
\[
 H=f|rs|/2^b,\qquad L=Q/(3\cdot4^b),\qquad D(P)=HL,\qquad (H,L)=1.
\]
Indeed the two raw horizontal numerators, after a common factor eight is removed, are the homogeneous forms obtained from \(A=r^3,\ B=-2s^3\) by \(U=A^3+6A^2B+3AB^2-B^3,\ V=-A^3+3A^2B+6AB^2+B^3\). Their signed common denominator is \(-3frsQ\). A prime \(p\ge5\) of \(rs\) divides neither numerator. A prime of \(f\) sees \(A/B=-2\bmod p\), so \(U/B^3=9\bmod p\). At a prime of \(Q=A^2+AB+B^2\), writing \(\lambda=A/B\) gives \(U/B^3=-3(\lambda+2)\), again nonzero since \(Q(-2,1)=3\). These cases are disjoint at \(p\ge5\). At three, \(Q=(r^3-s^3)^2+3s^6\) has valuation one and both numerators are divisible by nine. At two, odd \(r\) gives odd \(Q,U\); even \(r\) gives \(v_2(Q)=2,\ v_2(U)=v_2(V)=3\). This proves the formula including the third coordinate, whose denominator \(f\) remains.

## Exact prime cancellation on the same target

Before primitive normalization the tangent sends
\[
 (r,s,f)\longmapsto (R,S,F)=(r(r^3-8s^3),-2s(r^3-2s^3),f(r^3+4s^3)).
\]
These coordinates follow from the tangent line on the cubic and satisfy \(R^3-4S^3=nF^3\). Their common gcd is \(g=4^b\). At any odd prime other than three simultaneous divisibility of \(R,S\) is excluded by coprimality and \(8-2=6\). At three both are units. At two, \(R\) is odd for odd \(r\), while even \(r\) gives \(v_2(S)=v_2(F)=2\) and \(4\mid R\). Normalizing the sign of the denominator has no effect.

Writing \(D'=D(T(P))\), the exact overlap of the two denominators is
\[
                             \gcd(D(P),D')=H\gcd(L,91).
\]
For \(p\ge5\) dividing \(rsf\), substitution preserves the valuation of whichever of \(r,s,f\) is divisible and keeps the other two units. At \(p=2\) every power in \(H\) persists. Indeed for odd \(r\) one has \(v_2(S)=1+v_2(s)\). For even \(r\) of valuation \(a\ge2\), \(R/4\) has valuation \(a+1\); for \(a=1\) the old \(H\) is odd.

For \(p\mid L\), the three old parameters are units and \(p\ge5\). Put \(z=(r/s)^3\) in \(\mathbf Z_p\), \(q(z)=z^2-2z+4\). The new first coordinate can vanish only at \(z=8\bmod p\), forcing \(p\mid52\); the new second only at \(z=2\), forcing \(p\mid4\); and the new \(f\) only at \(z=-4\), forcing \(p\mid28\). A common valuation of \(q(z)\) and \(z-8\) or \(z+4\) is at most one at the relevant odd prime. For the new \(Q\), set \(A=z(z-8)^3,\ B=-8(z-2)^3\). Its value is, up to a unit, \(A^2-2AB+4B^2\). Modulo the polynomial \(q(z)\) this is \(3456(51z+58)\). The identity
\[
 51^2q(z)-(51z+58)(51z-160)=4\cdot7\cdot19\cdot37
\]
bounds the common valuation by one at each possible odd prime other than three. There is no cubic residue solving \(q(z)=0\) at 19 or 37. At 7 the only such cube is 6, where the new ratio of cubes is again 6 and the other new factors are units. At 13 the only such cube is 8, where exactly the new first coordinate vanishes. This gives the equality.

Thus the large factor \(L\) disappears in a single change, apart from at most one power each of seven and thirteen. If either of these primes occurs in \(L\), it divides the denominator of every trace from \(B_n(\mathbf Q)\). In the first case \(n\equiv\pm2\bmod7\). Among nonzero cubic slopes with nonvanishing coordinates and denominator, only \(z=6\) has \(z-4\) in that cubic class. In the second case \(n\) belongs to four times the nonzero cubes modulo thirteen, and only \(z=8\) can give that class. At either prime an input with a nonunit \(r,s\), or \(f\) already has a pole, and an input at the indicated slope has a pole through \(Q\).

There is a stronger prime statement in the reverse direction. Define \(J=|r^3+4s^3|/4^b\), so that the new primitive denominator on \(B_n\) is \(f'=fJ\). Then \(\gcd(J,D(P))=1\). Indeed \(J\) is odd, is prime to three, and cannot meet \(rs\) or \(f\) away from two: a common prime of \(f\) and \(r^3+4s^3\) would divide \(8s^3\). A common prime of \(L,J\) could only be seven, but \(z=-4=3\bmod7\) is not a cube. Thus every prime in \(J\) is an actual denominator prime removed by the inverse step.

In fact \(J>1\) for every hard input except \((r,s)=\pm(2,-1)\). For odd \(r\), equality requires \(r^3+4s^3=\pm1\); the only positive-right-side solution is \((1,0)\). For even \(r=2a\), it requires \(s^3+2a^3=\pm1\); on the positive side the solutions are \((s,a)=(1,0),(-1,1)\). The two complete lists were computed using PARI's unconditional Thue algorithm. At the remaining case cubefreeness and primitivity force \(f=1\) and \(n=\pm12\), where the computed denominators \(7,327740\) give strict prime deletion too. [PARI verification](pure_cubic_trace_predecessor.gp) · [PARI Thue documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

The \(J_i\) along any forward orbit are pairwise coprime because each divides all subsequent \(f_j\), and \((J_j,f_j)=1\). At most one step has \(J_i=1\), by the exceptional computation and strict growth below. After \(m\) steps the last trace has at least \(m-1\) distinct denominator primes from these factors, of which at most the number of prime divisors of the initial trace denominator can occur at the initial endpoint. Each inverse removes at least one existing prime even when other primes enter.

## Strict contraction and its inverse

Write \(h=\max(|r|,|s|)\). Since \(4Q=(r^3-4s^3)^2+3r^6\) and \(Q=(r^3-s^3)^2+3s^6\), one has
\[
 h^7/32\ \le D(P)\le 5h^9 .
\]
The upper bound uses \(Q\le7h^6\), \(|rs|\le h^2\) and \(f^3\le5h^3/|n|\). The new height satisfies \(h'\ge h^4/81\). For \(|r|\ge3|s|\) one has \(|R|\ge h^4/2\). For \(|s|\ge|r|\), one has \(|S|\ge2h^4\). Between these two ranges, \(R/r+S/(2s)=-6s^3\) gives \(\max(|R|,|S|)\ge4|s|^4\ge4h^4/81\). In all cases divide by \(g\le4\). Now \(7^{19}>160\cdot81^7\), proving \(D'>D\) for \(h\ge7\). For \(h\le6\), the 22 signed primitive pairs satisfying the hard congruence all satisfy the same strict inequality. The finite Lean computation cancels the common positive factor \(f\) before comparing.

At a prescribed slope \(b=r/s\), the fixed-level inverse exists exactly when
\[
                           u^4+2b u^3-8u-4b=0
\]
has a rational root. The slope map is \(u\mapsto-u(u^3-8)/(2(u^3-2))\). For a root, write the *given* affine second parameter as \(s_1=s/f\). The predecessor parameters are
\[
 s_0=-s_1\frac{u^3+4}{2(u^3-2)},\qquad r_0=u s_0 .
\]
The denominators and numerator \(u^3+4\) cannot vanish over \(\mathbf Q\), and the tangent-level identity shows \(r_0^3-4s_0^3=n\) exactly. Given an unlabelled ordinary rational triple at level \(n\), test each of its three coordinates \(z\): set \(v=-z\), check whether \((v^3-n)/4\) is a rational cube \(c^3\), and compare the other two entries with the trace formula up to order. This identifies any applicable binary mark without requiring its construction history. The rational-root theorem then decides a strict decrease at that mark. For instance on \(n=12\) the binary mark \((8,5)\) has trace denominator \(327740\). Its predecessor \((2,-1)\) yields denominator seven and ordinary triple \((19/7,1/7,-2)\) up to ordering of the first two entries. Trace at the predecessor still has a pole at seven.

There is at most one rational predecessor. On a smooth cubic with a rational point, tangent residual is a translate of multiplication by \(-2\) on its Jacobian. For \(B_n\) that Jacobian has the diagonal-cubic model \(y^2=x^3-432(4n)^2\). A rational point of order two would require \(432(4n)^2\) to be a rational cube, contradicting its valuation \(5\) at three. [Fisher, Lemma 3.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/ceselmer.pdf#page=3)

Starting with any binary mark \(P\) on the prescribed \(n\), iterating \(T\) gives distinct rational marks of strictly increasing trace denominator by the proved inequality. Reversing arbitrarily long finite portions gives the stated descending chains. No rank theorem or specialization input is needed. Each reverse path must terminate since the denominator decreases strictly; the rational-root test does not assert that its terminal denominator is one.

For cubefree hard \(n\), the trace itself has denominator one only at \(n=\pm3\). Indeed \(H=1\) gives \(f=1\), \(|s|=1\), and \(|r|=1\) or \(2\). The hard congruence leaves the cases \(\pm(1,1)\) and \(\pm(2,-1)\); the latter has \(L=7\). However, at each predecessor with \(f=1\) one can test whether \(20r^2-100rs+161s^2\) is a square and use the resulting ordinary integral triple with third coordinate \(r-5s\). Consequently on the \(\gg X^{1/3}\) distinct squarefree hard levels \(|n|\le X\) supplied by the earlier sextic, there are arbitrarily long reverse chains ending in a successful global integral return after this coordinate change. The procedure can detect the success from an unlabelled rational triple on such a chain, by trying the three coordinate choices and iterating the unique rational predecessor test. Termination follows from strict decrease. [Integral square test and sextic count](pure_cubic_opposite_labels.md)

The isogeny supplier identity, tangent identity, residual quadratic norms, rational slope test, polynomial elimination, cubic residues, and finite small-height cases and the implication from the displayed height bounds at large height were verified in Lean. The valuation analysis and large-height estimates are written proofs. [Lean certificate](PureCubicTracePredecessor.lean)

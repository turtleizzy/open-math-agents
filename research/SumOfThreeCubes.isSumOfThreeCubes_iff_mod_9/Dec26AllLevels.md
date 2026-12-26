# Cubic reciprocity at arbitrary levels and a class missed by rational points

## What the theorems say

[AllLevels](Dec26AllLevels.lean) proves that $a^3+b^3+z^3=nt^3$ with $a,b,z,n,t\in\mathbb Z$ and $t\ne0$ implies $3\mid\mathrm{test}(n,a,b)$. The computation uses neither $z$ nor $t$. It allows repeated prime factors, primes dividing both the level and the norm, common numerator factors, both signs, $a+b=0$, and $n=0$.

[Missing](Dec26Missing.lean) proves the following for **every integer noncube** $n\not\equiv4,5\bmod9$. Put $M=9|n|$. There are two fixed residues $x,y\bmod M$ with both properties below.

1. For every positive integer $m$ there are integers $a,b,z$ with $a\equiv x,\ b\equiv y\bmod M$ and $a^3+b^3+z^3\equiv n\bmod m$.
2. No integers $a,b,z,t$ with $\gcd(t,M)=1$ satisfy $a\equiv tx,\ b\equiv ty\bmod M$ and $a^3+b^3+z^3=nt^3$.

Only this chosen residue class is excluded. Neither theorem asserts that an integer level lacks a representation. The second theorem concerns an obstruction to approximation. For comparison, the geometric argument of [Colliot-Thélène and Wittenberg, Lemma 4.4 and Proposition 4.6](https://arxiv.org/pdf/0911.3539#page=11) proves surjectivity of a local Brauer evaluation for $p\ne3$ and valuations one or two. The proofs here work directly with congruences. They make no identification of the test with a generator of a Brauer group.

## Evaluating the first test

Write $\omega^2+\omega+1=0$, $\operatorname{im}(r+s\omega)=s$ and $N(r+s\omega)=r^2-rs+s^2$. Unless $a=b=0$, divide both by their positive gcd to obtain $x,y$. Use the following data.

| Condition | $U$ | $L$ | $k_0$ |
|---|---|---|---|
| $3\nmid x+y$ | $x+y\omega$ | $x+y$ | 1 |
| $x+y=3s$ | $x-s+s\omega$ | $9s$ | 0 |

For $U=u+v\omega$ use $k=0$ if $3\mid v$, otherwise $k=2$ if $3\mid u$, otherwise $k=1$. Set $C=\omega^k U=r+s'\omega$, $Q=N(C)$, $j=(k_0-k)\bmod3$. [PrimaryChart](Dec26PrimaryChart.lean) proves $3\mid s'$, $3\nmid Q$, $\gcd(Q,L)=1$ and $QL=x^3+y^3$.

For each $q^e\parallel |n|$ use an integer $d_q$ as follows.

* If $q\mid Q$, then $q\equiv1\bmod3$. Use $d_q=j(q-1)/3$.
* At three take the unique $d_q\in\{0,1,-1\}$ with $s'\equiv3r d_q\bmod9$.
* Otherwise put $h=(q-1)/3$ for $q\equiv1\bmod3$, and $h=(q+1)/3$ for $q\equiv2\bmod3$. Write $C^h=A+B\omega$. Start with 0 if $q\mid B$, $-1$ if $q\mid A$, and 1 otherwise. Reverse the sign for $q\equiv2\bmod3$.

The required congruence is $\sum e d_q\equiv0\bmod3$. For $n=0$ or $a=b=0$ the test is zero by definition or simplification. For example $1^3+(-4)^3+7^3=35\cdot2^3$. Here $C=1+3\omega$, $j=2$, $Q=7$. The contributions at five and seven are $-1$ and $4$. Dropping the shared prime would reject this rational point. Compare the integral cubic reciprocity test in [Booker and Sutherland, §3](https://arxiv.org/pdf/2007.01209#page=8).

## Why the correction works

The [regular rules](Dec26RationalReciprocity.md) are evaluated by [powers](Dec26CharacterPower.lean) and [integer digits](Dec26CharacterDigit.lean). To treat shared primes put $m=|n|>0$. For $q\mid Q$ set $d=v_q(Q)$, $e=v_q(m)$, $Q_0=Q/q^d$, $m_0=m/q^e$, $h=(q-1)/3$. The [adjusted product law](Dec26AdjustedLaw.lean) attaches cube roots of unity $A_q$ to the union of the prime supports of $m,Q$. Their product is one. At $q\nmid Q$ the factor is the ordinary character raised to $e$. At $q\mid Q$, for any reduction $f:\mathbb Z[\omega]\to\mathbb F_q$ with $f(C)\ne0$, one has
$$
 f(A_q)(Q_0 f(C))^{he}=m_0^{hd}.
$$

This relation is [multiplicative](Dec26AdjustedLocal.lean). For a Jacobi generator $J=J(\chi,\chi)$ of norm $q$, the factor at its own prime is $\chi(m_0)^2$. In the reduction where $J$ survives, [the inverse formula](Dec26JacobiInverse.lean) gives $f(\chi(u))u^h=1$ for units. Indeed the opposite orientation would force $f(J)=\sum_x x^h(1-x)^h=0$ since $2h<q-1$. Moreover $f(J)^h=1$ by [applying reciprocity at the primes of the trace](Dec26JacobiTrace.lean). The other factors multiply to $\chi(m_0)$, proving the [generator case](Dec26AdjustedJacobi.lean). Factoring the primitive argument and using conjugation proves the product law.

Write $g=\gcd(a,b)$. With a possible sign change of $t$ the equation becomes $g^3 QL+z^3=mt^3$. [Division in blocks of three](Dec26Tame.lean) and [removal of the two scaling cubes](Dec26TameScaled.lean) give $(Q_0 L)^{he}=m_0^{hd}$ in $\mathbb F_q$. Hence $f(A_q) f(C)^{he}=L^{he}$. Put $D=\omega^j C$. In the first chart $L=-D-\bar D$. In the second, writing $\delta=1+2\omega$, $L=\delta^3(D-\bar D)$. Since $f(\bar D)=0$, $L/f(D)$ is a nonzero cube in either case. Faithfulness on the cube roots gives $A_q=\omega^{jhe}$. This includes $e=0$. Now the imaginary coefficients add modulo three. [Rotation](Dec26Rotation.lean) · [Shared-prime formula](Dec26Shared.lean) · [Summation](Dec26AllLevels.lean)

## Constructing a missed class

Choose $p$ with $3\nmid v_p(|n|)$. We arrange a nontrivial character at this prime alone. Here we can keep the norm prime to $n$ and use the regular product theorem. The argument is $C=-b+(a-b)\omega$ when $n\equiv\pm3\bmod9$, and $a+b\omega$ otherwise. At three choose $a$ a unit and $3\mid\operatorname{im}(C)$ with $9\mid\operatorname{im}(C)$ exactly if $p\ne3$. [ThreePatch](Dec26ThreePatch.lean) constructs suitable residues modulo 27 and [UnitLift](Dec26UnitLift.lean) lifts while preserving them modulo nine. At other unmarked level primes use $(a,b,z)=(1,-1,0)$ in the first case and $(1,0,-1)$ in the second. These have trivial character.

For $p\ne3$ we need a smooth point on $a^3+b^3+z^3=0$ over $\mathbb F_p$ with nonzero norm and a nontrivial power test.

* For $p\equiv1\bmod3$ put $h=(p-1)/3$ and take a primitive cube root $w$. There exists $x$ with $x^h=w$ and $(1-x)^h=w^2$. Otherwise on the finite coset $S=\{x:x^h=w\}$ use $z(x)=x$ when $(1-x)^h=1$ and $z(x)=1/x$ otherwise. The latter case has $(1-x)^h=w$, so $(1-z(x))^h=1$ in both cases. The two branches land in disjoint power classes and are injective. For $g\in S$, $x\mapsto g(1-z(x))$ is an injection $S\to S$ missing $g$, a contradiction. [Complements](Dec26Complements.lean)
* Interchange $x$ and $1-x$ if necessary to avoid a specified character value. Take $a+wb=-wx$, $a+w^2 b=1$. Then $a^3+b^3=x(1-x)$ is a nonzero cube. The ratio of the two linear forms realizes the required nontrivial test after either rotation. [SplitPatch](Dec26SplitPatch.lean)
* For $p\equiv2\bmod3$ take $b=1$ and vary $a$. Every residue is a cube. In the quadratic extension the ratio of the two linear forms, times a fixed nonzero constant, takes $p$ distinct values. At most $(p+1)/3$ are roots of the power equation. [InertPatch](Dec26InertPatch.lean)

[Detect](Dec26Detect.lean) proves invariance under projective unit scaling. [Exclusion](Dec26Exclusion.lean) shows that the lone nontrivial factor raised to the prescribed multiplicity contradicts reciprocity. [LocalPatch](Dec26LocalPatch.lean) and [PatchCRT](Dec26PatchCRT.lean) construct simultaneous solutions to every finite list of congruences. Finally a fixed pair of residues works for all moduli. If each pair failed at some modulus, the product of the finitely many failing moduli would be impossible. This is [noncube_missing](Dec26Missing.lean).

The combined Lean 4.33.1 check audited 810 proof declarations in 66 research modules. Only propext, Classical.choice and Quot.sound occur among their axioms. Neither the local count nor the open assertion of global integral existence is assumed in these proofs.

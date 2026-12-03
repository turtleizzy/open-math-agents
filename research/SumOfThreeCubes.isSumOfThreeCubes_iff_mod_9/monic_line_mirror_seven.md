# Squarefree hard levels certified by a single real mirror

The real quadratic field \(\mathbf Q(\sqrt7)\) in [the monic-line criterion](monic_line_mirror.md) works for at least \(C X^{1/3}\) distinct positive squarefree levels \(n\le X\) with \(n\equiv3,6\bmod9\), for some \(C>0\) and all sufficiently large \(X\). All three resulting integral coordinates can be made distinct.

For integers \(s,j\), put \(w=42j\) and form

\[
 r=-s^2+7w^2,\qquad v=-s^2+28w^2,\qquad t=6s^2+42sw+84w^2.
\]

The algebraic integer \(\gamma=(3+\sqrt7)(s+w\sqrt7)(s+2w\sqrt7)\) has trace \(t\) and norm \(2rv\). Consequently
\(t^2-8rv=28(s+2w)^2(s+7w)^2\). The sextic level \(F(s,w)=t^3-6rvt+3rv(r+v)\) has coefficients, in decreasing powers of \(s\),

\[
 3(58,\ 1428,\ 13965,\ 69972,\ 192423,\ 279888,\ 171500).
\]

It has nonzero discriminant. In fact its reduction with \(w=1\) modulo five is
\(f=-s^6-s^5+s^3-s^2-s\); its leading coefficient is a unit and a Bézout relation modulo five is
\[
 (-s^4+s^3-2s^2-2s+1)f+(s^5+s^3+s^2+s-1)f'=1.
\]
The substitution \(w=42j\) preserves separability over \(\mathbf Q\). The resulting integral binary sextic has no fixed prime square divisor since \(F(1,0)=174=2\cdot3\cdot29\). The squarefree-value theorem for binary sextics therefore gives an asymptotic positive constant times \(X^{1/3}\) **distinct** squarefree signed values of absolute value at most \(X\). Every value is a multiple of three and its squarefreeness makes it \(3\) or \(6\bmod9\). Negating the three coordinates as needed leaves at least half as many distinct positive levels. [Stewart and Xiao, Theorem 1.1](https://arxiv.org/pdf/1612.00487)

For any such specialization \(\gcd(s,w)=1\), since every common prime would divide the sextic value to exponent at least six. In particular \(s\) is prime to 42, so \(r,v\) are odd, equal modulo four, and both \(2\bmod3\). The level is \(2\bmod4\) and \(3\bmod9\): indeed \(w\) is divisible by 2 and 3, all mixed coefficients with a single \(w\) are divisible by 12, and the remaining terms contribute multiples of four and nine respectively (the latter also uses the content three). Hence the congruences of the criterion hold. To check \(\gcd(rv,F)=1\), a prime \(p\mid r v,F\) would divide \(t\), since \(F\equiv t^3\bmod p\). Primes of 42 are excluded directly. For \(p\nmid42\), \(r=0\bmod p\) gives \(t=42w(s+3w)\bmod p\), and \(v=0\bmod p\) gives \(t=42w(s+6w)\bmod p\). In the first case \(s^2=7w^2=9w^2\bmod p\); in the second \(s^2=28w^2=36w^2\bmod p\). Both contradict primitivity.

The excluded polynomials defining \(D=0\) or an equality between two of the terminal coordinates are nonzero homogeneous polynomials in \(s,w\). This is immediate from the displayed forms; for instance \(r-v=-21w^2\) and \(2t-2r-v,\ 2t-r-2v,\ t^2-2rv\) are all nonzero at \((1,0)\). Each excludes only finitely many primitive pairs, since it has finitely many projective roots. Else the quadratic mirror is genuinely \(\mathbf Q(\sqrt7)\), with the explicit cube \(\eta=\gamma^3\) up to conjugation. The output is \((t-r,t-v,r+v-t)\). Negating the triple negates \(r,v,t,b\) and preserves the same field and criterion.

[MonicLineMirrorSeven.lean](MonicLineMirrorSeven.lean) checks the sextic, the quadratic field identity, both coprimality identities, the seed, and the Bézout certificate. The count of squarefree values uses the cited arithmetic theorem. This construction gives a growing set of original levels with certified integral outputs. Its parameterization gives no claim for an arbitrary prescribed integer beyond this set.

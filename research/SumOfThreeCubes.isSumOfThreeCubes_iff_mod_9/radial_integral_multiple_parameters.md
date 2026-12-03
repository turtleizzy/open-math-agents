# Finding all integral radial marks divisible by a prescribed index

For every fixed nonzero target \(n\) and each fixed integer \(m\ge2\), the set of integral nontorsion points that equal \([m]P\) for a rational point on one of the three marked radial flex planes through them is **finite and effective across all these planes**. For \(m=2\) and cubefree \(n\), at most \(4\tau(|n|)\) rational parameters need testing, followed by signed divisor and rational cube tests. The [doubling implementation](radial_integral_halves.py) enumerates the marks and their halves with exact arithmetic, identifying points related by interchange of the first two coordinates. For \(m=3\) the set is empty on every cubefree level. [Tripling theorem](radial_integral_triple_exclusion.md)

## The integer test for a rational half

Write \(S=x+y, W=x-y\), \(r=1-SW^2/n=a/b\) with \(b>0\) and \(\gcd(a,b)=1\). Set \(s=2a+b\), \(f=a^2+4ab+b^2\). The duplication formulas imply
\[
 S_2W_2^2=n\frac{(r^2+4r+1)^2}{(1+2r)^3}=\frac{n f^2}{b s^3}.
\]
For nontorsion input the indicated quantities are nonzero. If the double is integral, the displayed rational number is an integer. As \(\gcd(f,b)=1\) we get \(b\mid n\). The identity \(f=s^2-3a^2\) gives an exact test. When \(3\nmid s\), the integer \(f\) is coprime to \(bs\), so we require \(bs^3\mid n\). When \(s=3t\), the integer \(f/3=st-a^2\) is coprime to \(bs\), so we require \(bs^3\mid9n\). In each branch that divisibility also suffices for the displayed product to be integral. For cubefree \(n\), necessarily \(s\in\{-3,-1,1,3\}\). Lean checks the exact test and the four values. [Parameter divisibility](RadialIntegralHalfParameters.lean) · [Cleared duplication identities](RadialCyclicPrimeGenerator.lean)

Enumerate admissible \(b,s\) and recover \(a=(s-b)/2\). Put \(L=n f^2/(b s^3)\). For each signed \(W_2\) whose nonzero square divides \(L\), set \(S_2=L/W_2^2\), test parity of \(S_2,W_2\), and test whether \((4n-S_2^3-3S_2W_2^2)/4\) is an integer cube \(z_2^3\). Recover and verify the half through
\[
   U=(1-r)/(1+2r),\qquad V=(r^2+4r+1)/((r-1)(2r+1)),\qquad
   S=S_2/U,\quad z=z_2/U,\quad W=W_2/V.
\]
The implementation checks the original equation, exact elliptic doubling and nontorsion. At \(n=51597\) it gives the half \((-39,186,42)/5\) of \((36,13,14)\); at \(n=42\) there are no rational halves of integral nontorsion marks on any of the marked radial planes.

## General fixed index

On the short model \(y^2=x^3+B\), with \(x_E\) denoting the Weierstrass abscissa, the earlier coordinate transformation gives \(r=-(1+4B/x_E^3)/3\). After scaling over a sixth-root extension this is the fixed degree-six function \(\pi=-(1+4/x_E^3)/3\) on \(E_1:y^2=x_E^3+1\). Over the algebraic closure it is the quotient by the six origin-preserving automorphisms. Multiplication by \(m\) commutes with them, so \(\pi\circ[m]=L_m\circ\pi\) for a rational map \(L_m\) on the parameter line. The map is defined over \(\mathbb Q\) by uniqueness, and computable using the rational group law or division polynomials. In particular it works on all the original twists. [Weierstrass parameter calculation](radial_third_cofactors.md)

Write the rational map by coprime homogeneous integer forms \([F:G]\) of the same degree. At a rational parameter \([a:b]\) in lowest terms, the integer \(\gcd(F(a,b),G(a,b))\) divides their fixed nonzero homogeneous resultant, by the two Bézout identities for powers of the coordinates. If \(Q=[m]P\) is integral, then \(nL_m(r(P))=n-S_QW_Q^2\) is an integer. Its parameter is finite since \(Q\) is nontorsion. Thus \(G(a,b)\) divides \(n\operatorname{Res}(F,G)\).

The fiber of \(\pi\) above infinity is the pair \((0,\pm1)\). Multiplication by \(m\) has \(m^2\) distinct geometric preimages for each, so the denominator of \(L_m\) has at least \(\lceil m^2/3\rceil\) distinct geometric roots after taking the automorphism quotient. For \(m\ge3\) there are at least three. Factor the fixed denominator over \(\mathbb Q\). If it has an irreducible factor of degree at least three, its value at \((a,b)\) belongs to a finite signed divisor set and ordinary Thue equations give all possibilities. Otherwise the denominator has two nonproportional irreducible factors of degree one or two. There are finitely many possible nonzero values \(c_i\) of these two factors. For homogeneous factors \(G_i\) of respective degrees \(d_i\), the nonzero homogeneous polynomial \(c_2^{d_1}G_1^{d_2}-c_1^{d_2}G_2^{d_1}\) restricts the projective parameter to a finite effective set. For \(m=2\) the explicit preceding argument treats its two rational poles. [Effective Thue equations](https://research.tue.nl/en/publications/how-to-explicitly-solve-a-thue-mahler-equation/)

For each surviving input slope recover the fixed integer \(L=n(1-L_m(r))\). It is nonzero for a nontorsion affine output. Enumerate \(W_Q^2\mid L\), set \(S_Q=L/W_Q^2\), and perform the cube and parity tests above. Finally compute all rational preimages under \([m]\) on the resulting fixed elliptic plane, a finite system computable by univariate division-polynomial factorization and verification. This proves the stated fixed-index finiteness. It does not give a uniform bound on the prime divisors of an arbitrary successful index.

# The degree-nine cyclotomic branch has no 3-integral specialization

Let \(H(t)=At^3+t+c\), with \(A,c\in\mathbf Q\) and \(A\ne0\). If \(114-H^3\) is irreducible over \(\mathbf Q\) and there is a rational-function identity \(x^3+y^3+H^3=114\), then \(H(\mathbf Q_3)\cap\mathbf Z_3\) is empty. Thus any such cubic chart capable of an integer specialization belongs to the remaining pure-cubic-field branch. An affine rational change of parameter gives the same conclusion for any cubic whose depressed linear coefficient is nonzero.

The global isogeny descent and the local-field argument in this note are written proofs. Lean checks the finite valuation alternatives, an exact discriminant identity, and the final obstruction in the truncated residue ring. PARI independently verifies the local degree, ramification break and uniformizer expansions. [Lean checks](CyclotomicCubicLocal.lean) · [Exact PARI replay](cyclotomic_cubic_3.gp)

## The global field and its completion

Write \(\theta=\sqrt[3]{114}\) and choose a real \(\beta\) with \(H(\beta)=\theta\). The degree of \(\mathbf Q(\beta)\) is nine by irreducibility. Over \(K=\mathbf Q(\zeta_3)\) this degree is still nine, by coprimality of 2 and 9. The one-factor isogeny descent gives \(\zeta_9\in K(\beta)\). The two cyclic cubics \(K(\theta)\) and \(K(\zeta_9)\) are distinct, since their normal fields over \(\mathbf Q\) have nonabelian and abelian Galois group respectively. Their compositum therefore equals \(K(\beta)\). The fixed field of the chosen complex conjugation is exactly \(\mathbf Q(\theta,\eta)\), where \(\eta^3-3\eta+1=0\) generates \(\mathbf Q(\zeta_9)^+\). Taking the real subfield yields \(\mathbf Q(\beta)=\mathbf Q(\theta,\eta)\). [Global isogeny-descent argument](cubic_coordinate_descent.md)

Set \(L=\mathbf Q_3(\theta)\), \(D=\mathbf Q_3(\eta)\), \(M=LD\). For a finite totally ramified local field \(T\), write \(v_T\) for its integer-normalized valuation. Put \(\delta=1+\eta\), so \(\delta^3-3\delta^2+3=0\) is Eisenstein. The ring of integers of \(D\) is \(\mathbf Z_3[\delta]\), and the derivative has valuation four there. Since \(D/\mathbf Q_3\) is cyclic of degree three, the two differences of \(\delta\) from its nontrivial conjugates both have valuation two. The cubic for \(\theta\) is also Eisenstein. Set

\[
b=\theta/\delta-1,\qquad \pi=\delta/b .
\]

The identity \(b^3+3b^2+3b=(39-\delta^2)/(\delta^2-1)\) gives \(v_D(b)=2/3\) in the extended valuation. Indeed \(b\) reduces to zero and the right side has valuation two, strictly below three. Hence \([M:D]=3\) is totally ramified, \([M:\mathbf Q_3]=9\), and this is the unique completion of the global degree-nine field at 3. In \(M\) the valuations of \(\theta,\delta,b,\pi\) are \(3,3,2,1\).

The extension \(M/L\) is cyclic of degree three. For its generator \(\sigma\), the difference \(\sigma\delta-\delta\) has valuation six. The formula \(\sigma b-b=-\theta(\sigma\delta-\delta)/(\delta\,\sigma\delta)\) gives valuation three. The numerator of \(\sigma\pi-\pi\) has terms of valuations eight and six and its denominator has valuation four. Thus
\[
v_M(\sigma\pi-\pi)=2.
\]
In particular for any nonzero \(x\in M\) whose valuation \(m\) is prime to three,
\[
v_M(\sigma x-x)=m+1 .
\]
To see this write \(x=\pi^m u\). For every unit \(u\), one has \(\sigma u-u\in(\pi^2)\), by lifting its residue from \(\mathbf Z_3\) and using \(\sigma\pi-\pi\in(\pi^2)\). The power \((\sigma\pi/\pi)^m\) differs from 1 to exact order one. For an element generating the cubic extension, its two conjugate differences have equal valuation, so the derivative of its monic cubic has valuation twice that number.

Suppose now \(t_0\in\mathbf Q_3\) gives \(z=H(t_0)\in\mathbf Z_3\). Put \(a=v_3(A)\), \(d=\beta-t_0\). Its norm to \(L\) is \((\theta-z)/A\). Because \(M/L\) is totally ramified with residue degree one, \(v_M(d)=v_L(\theta-z)-3a\). The two possible valuations of \(\theta-z\) are zero and one.

## Unit values

Assume \(z\in\mathbf Z_3^*\). Write \(d=\theta^{-a}\gamma\) with \(\gamma\) a unit of \(M\). Translating the cubic and substituting gives
\[
\alpha\gamma^3+B\gamma^2+C\gamma+z-\theta=0,
\quad
\alpha=A114^{-a},\quad
B=3At_0\theta^{-2a},\quad C=(1+3At_0^2)\theta^{-a}.
\]
Here \(\alpha\) is a rational 3-adic unit. All conjugates of \(\gamma\) are units with the same residue. The normalized cubic is integral, and its reduction is a cube of a linear polynomial in characteristic three, so \(v_L(B),v_L(C)\ge1\), allowing infinity for zero.

At least one of those two valuations must be exactly one. Otherwise, shifting \(\gamma\) by a lift of its residue in \(\mathbf Z_3\) leaves constant term \(-\theta+O(\theta^2)\), since \(\alpha u^3+z\) is a rational multiple of three at such a lift \(u\). Its conjugates all have positive valuation, and their product now has valuation one in \(L\), hence \(\gamma-u\) is a uniformizer in \(M\). The break formula forces its monic derivative to have valuation four. The three derivative terms \(3\alpha\gamma^2,2B\gamma,C\) all have \(M\)-valuation at least six, a contradiction.

For nonzero \(t_0\) let \(j=v_3(t_0)\) and \(h=v_3(1+3At_0^2)\). For finite \(h\),
\[
v_L(B)=3+a+3j,\qquad v_L(C)=3h-a .
\]
When \(1+a+2j\) is positive, negative or zero, \(h\) is respectively zero, \(1+a+2j\), or nonnegative. The two lower bounds and their minimum of one leave the following four cases, as checked in Lean.

1. \(j=-1,a=1,h\ge1\).
2. \(j>0,a=-1,h=0\).
3. \(j>0,a=-1-3j,h=-j\).
4. \(j=0,a=-1,h=0\).

If \(C=0\), the same first case follows directly from \(v_L(B)=1\) and \(1+a+2j=0\). If \(t_0=0\), then \(v_L(C)=1\) gives \(a=-1\), and the derivative contradiction in case 2 applies.

In case 2, \(v_M(d)=3\) and \(v_M(\beta)=3\). The monic derivative \(3\beta^2+A^{-1}\) has valuation nine, an odd number. In case 3, \(v_M(d)=3+9j>9j=v_M(t_0)\), so the same derivative has valuation \(9+18j\), again odd. Neither can be the sum of two equal conjugate-difference valuations.

In case 4 put \(A_0=3A,c_0=3c\). Both are units, since \(z\) is integral and the cubic term at \(t_0\) has valuation \(-1\). The condition \(h=0\) gives \(A_0\equiv1\pmod3\). The monic cubic for \(\beta\) has discriminant \(-27[4+A_0(c_0-3\theta)^2]/A_0^3\), of odd \(L\)-valuation nine. A cyclic cubic has square discriminant.

In case 1 let \(A=3A_0,u=3t_0,c_0=9c\). These normalized constants are units and
\[
c_0=-A_0u^3-3u+9z,\qquad 1+A_0u^2\equiv0\pmod3.
\]
The identity \(4+A_0(-A_0u^3-3u)^2=(1+A_0u^2)^2(4+A_0u^2)\) has right side divisible by 27. The nonzero 3-adic residue of \(z\) therefore forces \(v_3(4+A_0c_0^2)=2\). In the discriminant of the cubic for \(U=3\beta\), replacing \(c_0\) by \(c_0-9\theta\) changes this bracket only to \(L\)-order at least seven. The discriminant has odd \(L\)-valuation \(9+6=15\), again impossible.

## Values divisible by three

Now \(z\in3\mathbf Z_3\), including zero. We have \(v_M(d)=1-3a\), prime to three. The break formula forces
\[
v_M(3\beta^2+A^{-1})=4-6a .
\]
Expand the derivative at \(t_0\). The rational constant \(3t_0^2+A^{-1}\), the linear term \(6t_0d\), and the quadratic term \(3d^2\) have valuations congruent respectively to zero, one and two modulo three whenever nonzero. Exactly the middle term must attain the required valuation. In particular \(t_0\ne0\), and \(10+9j-3a=4-6a\), so \(a=-2-3j\). Consequently \(v_M(d)=7+9j>9j\) and \(v_M(\beta)=9j\). The individual derivative terms \(3\beta^2,A^{-1}\) have valuations divisible by nine, although their sum does not have valuation divisible by three. They therefore have equal valuations, giving \(9+18j=-9a\). Solving yields \(j=-1,a=1\).

Write \(A=3A_0,u=3t_0,U=3\beta,c_0=9c\) as in case 1. Cancellation between the two derivative terms implies \(1+A_0u^2\equiv0\pmod3\), so \(A_0\equiv-1\pmod3\). For \(e=\pm1\) lifting the residue of \(u\), put \(U=e+\pi^7 y\). This is valid because \(v_M(U-u)=7\) and \(v_M(u-e)\ge9\). For \(g(T)=A_0T^3+3T+c_0\), the congruence \(g(e)\equiv g(u)=9z\equiv0\pmod{27}\) follows by Taylor expansion at \(u\). The equation \(g(U)=9\theta\) thus gives, with \(x=\pi^7y\),
\[
x^3+3e x^2\equiv-9\theta\pmod{\pi^{25}}.
\]

The explicit uniformizer identities needed here are
\[
3/\pi^9\equiv-1\pmod{\pi^6},\qquad
\theta\equiv\pi^3+\pi^5+\pi^6\pmod{\pi^7}.
\]
In fact \(b^3-\delta^2\equiv-39\pmod{\pi^{11}}\) by the defining equation for \(b\). Since \(b=\delta/\pi\), this first implies \(\delta\equiv\pi^3\pmod{\pi^6}\). Cubing gives \(\pi^9\equiv\delta^3=3(\delta^2-1)\equiv-3\pmod{\pi^{15}}\). Substituting this back into the \(-39\) term shows \(\delta\equiv\pi^3+\pi^6\pmod{\pi^7}\), and \(\theta=\delta+\delta^2/\pi\) gives the second identity.

Divide the displayed equation for \(x\) by \(\pi^{21}\). In \(\mathcal O_M/(\pi^4)=\mathbf F_3[\pi]/(\pi^4)\) it becomes
\[
y^3-e\pi^2y^2=-1-\pi^2-\pi^3 .
\]
The constant coefficient gives \(y\equiv-1\), then the quadratic coefficient gives \(e=1\). Writing \(y=-1+l\pi+O(\pi^2)\), the cubic coefficient on the left is \(l^3-l=0\), while on the right it is \(-1\). Lean also checks the entire four-coefficient obstruction by finite enumeration. This excludes the last possible integral specialization.

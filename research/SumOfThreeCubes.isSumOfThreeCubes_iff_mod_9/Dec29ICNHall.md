# Primitive paths above the two classes of valuation one at three

Put \(F(x,y,z)=x^3+y^3+z^3\) and \(H=\max(|x|,|y|,|z|)\). Fix an integer \(n\equiv3\bmod9\). Negating the triples and the target handles the class \(-3\bmod9\).

The [moving Davenport family](Dec26MAMovingSum.md) of degree 25 admits two primitive integral normalizations. For every \(k\ge0\), each sign gives a path of integer triples with
\[
 3^{k+2}\mid n-F,\qquad
 14(12\cdot3^k)^{25}\le H\le 130(24\cdot3^k)^{25},\qquad
 (12\cdot3^k)^6\le |F|\le21(24\cdot3^k)^6.
\]
In each path the parameter class is unique modulo \(3^k\). The same exponent \(6/25\) is available with growing simultaneous congruences at all but finitely many additional primes, with explicit dependence on the modulus below. For fixed \(n\) the signed error therefore has magnitude comparable to \(H^{6/25}\) for large \(k\). The error divided by the modulus still grows. No exact representation of an arbitrary target follows.

## Two signs with absolute constants

Write
\[
 R(t)=63+280t^6+672t^{12}+768t^{18}+512t^{24},\quad
 S(t)=3+20t^6+32t^{12}+32t^{18}.
\]
At every integral \(t\) these are divisible by 9 and 3 respectively. Use the following choices, with \(A=R(t)/9,\ B=S(t)/3\).

| sign | \(u\) | \(t\) | \(x,y\) | \(z\) | \(F=\Psi(j)\) |
| --- | --- | --- | --- | --- | --- |
| \(+\) | \(6j+1\) | \(2u\) | \(-2t^4\mp u A\) | \(2B\) | \(832u^6+8\) |
| \(-\) | \(3j+2\) | \(4u\) | \(t^4\pm u A\) | \(-B\) | \(-6656u^6-1\) |

In both rows \(F+13u^2(x+y)\) is constant, respectively 8 and \(-1\). In the first row \(x\) is odd. Thus the triples are primitive. [Lean checks the formulas and primitivity](Dec29ICNHallPath.lean).

For either choice \(\Psi(i)-\Psi(j)=9(i-j)(1+3w)\) for an integer \(w\). Indeed the polynomial has linear coefficient \(9\bmod27\) and all higher coefficients divisible by 27. Its constant term is \(3\bmod9\). Thus a displacement by \(3^k\) moves the next digit by one, and \(3^{k+2}\mid\Psi(i)-\Psi(j)\) if and only if \(3^k\mid i-j\). [The lifting proof in Lean](Dec29ICNHallLift.lean) chooses the representative \(3^k\le j<2\cdot3^k\). Then \(12\cdot3^k<t<24\cdot3^k\). The [coefficient bounds](Dec29ICNHallBounds.lean) give
\[
 14t^{25}\le |x|\le130t^{25},\quad |y|\le |x|,\quad
 10t^{18}\le |z|\le58t^{18},\quad t^6\le |F|\le21t^6.
\]

## Additional moduli

Let \(M\ge1\) be coprime to 78. For each prime \(p\mid M\) suppose there are \(\alpha,v\in\mathbf F_p^\times\) with
\[
    -\alpha^{75}(1+6656v^6)=n.                                    \tag{1}
\]
There is a signed integer \(a\) of either desired sign, \(1\le |a|\le 6\operatorname{rad}(M)\), such that for every \(k\ge0\), putting \(D=3^{k+1}M^k\), one gets a primitive integer triple with
\[
\begin{split}
 &3^{k+2}M^k\mid n-F,\qquad \operatorname{sign}(F)=-\operatorname{sign}(a),\\
 &14|a|^{25}(4D)^{25}\le H\le130|a|^{25}(8D)^{25},\\
 &|a|^{75}(1+6656D^6)\le |F|\le |a|^{75}(1+6656(2D)^6).
\end{split}
\]
The radical is the product of distinct prime factors. The choice of \(a\) is independent of \(k\).

Take \(a\equiv1\bmod6\) and \(a\equiv\alpha\bmod p\) at the specified primes by CRT. Homogenize the negative path at \(u=b/a\), multiplying the coordinates by \(a^{25}\). Explicitly, put \(R_*=a^{24}R(4b/a)\), \(S_*=a^{18}S(4b/a)\) and
\[
 x,y=(4b)^4a^{21}\pm bR_*/9,\qquad z=-a^7 S_*/3,\qquad
 F=L(a,b)=-a^{69}(a^6+6656b^6).
\]
The [homogeneous identities](Dec29ICNHallHom.lean) prove integrality. When \((a,2b)=1\) any common divisor divides \(a^{75}\) by the identity \(L+13a^{48}b^2(x+y)=-a^{75}\). But \(9x\equiv 2^{57}b^{25}\bmod a\), proving primitivity.

At each \(p\mid M\) start with \(b=\alpha v\bmod p\). Then \(L\equiv n\) and \(\partial L/\partial b=-39936a^{69}b^5\) is a unit. First lift to a simultaneous residue \(u\bmod M\). These give the hypotheses of the Lean structure [Start](Dec29ICNHallCRT.lean). The [composite-modulus lifting calculation](Dec29ICNHallHensel.lean) and [bounded CRT choice](Dec29ICNHallCRT.lean) then produce \(b\in[|a|D,2|a|D)\) satisfying the required congruence with \(b\equiv1\bmod a\). At three the negative path applies because \(a^{69}\equiv a^6\equiv1\bmod9\). The displayed size estimates now follow on paper by applying the same coefficient inequalities at \(t=4b/|a|\), using the larger of the two absolute values in the pair. The passage from (1) to the starting residue uses ordinary CRT and lifting on paper.

## Primes requiring a class check

When \(p\nmid n\), (1) always holds for \(p\ge5\) outside
\[
 7,\ 11,\ 13,\ 31,\ 61,\ 101,\ 151,\ 181,\ 211,\ 331,\ 601,\ 751,\ 1051,\ 1201,\ 1951,\ 2251.
\]
When \(p\mid n\) and \(p\nmid78\), (1) is equivalent to \(-1/6656\) being a sixth power in \(\mathbf F_p^\times\). The additional-modulus result thus covers every \(M\) avoiding a finite set of primes for each fixed nonzero \(n\).

Here is an elementary proof of the large-prime estimate. Extend multiplicative characters by zero at zero, including the trivial one. Set \(m=(75,p-1)\), \(d=(6,p-1)\). For a nontrivial character \(\chi\), orthogonality gives
\[
 \sum_{v\ne0}\chi(1+6656v^6)=
 \sum_{\eta^d=1}\overline\eta(-6656)\sum_x \eta(x)\chi(1-x)
\]
at \(p\nmid6656\). The inner Jacobi sum is \(-1\) for trivial \(\eta\) and has absolute value at most \(\sqrt p\) otherwise. Indeed, for \(\eta\ne1\) its squared modulus equals
\[
 \sum_{t\ne0}\eta(t)\sum_{y\ne0,1}
  \chi((1-ty)/(1-y)).
\]
The inner sum is \(p-2\) at \(t=1\), and \(-1-\chi(t)\) otherwise since the fractional linear map omits \(1,t\) on that domain. Hence the square is \(1\) if \(\eta\chi=1\) and \(p\) otherwise.

By character orthogonality again, the number of nonzero \(v\) giving any prescribed nonzero class modulo 75th powers, multiplied by \(m\), is at least
\[
 p-1-d-(m-1)(1+(d-1)\sqrt p)\ \ge\ p-81-370\sqrt p.
\]
This is positive for \(p\ge140000\). The remaining list follows by [finite enumeration](Dec29ICNHallClasses.py), checking the \((p-1)/m\) powers of all nonzero outputs until every class is found or all inputs are exhausted. The character calculation and this finite enumeration are separate from the Lean results.

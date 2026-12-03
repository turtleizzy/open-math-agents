# Deciding the squareclass of an exact denominator on a fixed pencil

Consider four homogeneous integer cubics \(P_1,P_2,P_3,F\) giving rational triples \((P_1/F,P_2/F,P_3/F)\) at a fixed target. Assume \(F\) is irreducible over \(\mathbf Q\) and some \(P_i\) is not proportional to \(F\). For a primitive integer pair \(x,y\), put
\[
 c(x,y)=\gcd(P_1(x,y),P_2(x,y),P_3(x,y),F(x,y)),\qquad D(x,y)=|F(x,y)|/c(x,y).
\]
Given a positive squarefree \(d\), there is an unconditional finite test deciding whether \(D=d w^2\) occurs. There is also a finite test for the additional requirement that \(w\) be squarefree and coprime to a prescribed positive integer. In either variant a positive decision gives order \(X^{1/6}\) distinct exact denominators up to \(X\). These are results on one input pencil at its original target. The underlying descent belongs to the classical theory of primitive solutions of binary-form power equations. Here the two resultant bounds track the exact common denominator of the evaluated cubic-surface point. [Darmon and Granville, binary-form power equations](https://doi.org/10.1112/blms/27.6.513)

## Finite list of conics

Take \(a=F(1,0)\ne0\), monic \(f(T)=a^2 F(T/a,1)\), and \(K=\mathbf Q(\theta)\) with \(f(\theta)=0\). Choose \(i\) as above and put \(R_0=|\operatorname{Res}(F,P_i)|>0\), using the homogeneous resultant. On a primitive pair one has \(c(x,y)\mid R_0\). Indeed the homogeneous resultant times a sufficiently high power of each coordinate belongs to the ideal of the two forms, and one coordinate is a unit at each prime. One can use a smaller certified bound instead.

Let \(S\) contain the primes dividing \(2adR_0\operatorname{disc}(f)\). Compute representatives of all classes \(\delta\in K^\times/K^{\times2}\) whose valuations are even at prime ideals outside \(S\). This is finite and effective. For an explicit construction enumerate the parity ideals \(I=\prod_{\mathfrak p\mid S}\mathfrak p^{e_{\mathfrak p}}\) with \(e_{\mathfrak p}=0,1\). For each ordinary ideal class representative \(J\) with \(IJ^2\) principal, take a generator and multiply by representatives of the units modulo squares. This is exhaustive by factoring a principal fractional ideal. If the class number is odd there is exactly one ideal class \(J\) for each \(I\), since squaring acts bijectively on the class group. Equivalently one may use \(S\)-units and the 2-torsion in the \(S\)-class group. Number-field class and unit computations in an implementation must use certified output. [PARI number-field algorithms and certification](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#bnfcertify)

The list captures \(\alpha=ax-\theta y\) at every solution because
\[
                       N_{K/\mathbf Q}(\alpha)=a^2 F(x,y).
\]
At \(p\notin S\) dividing its norm, \(y\) is a unit since \(a\) and the parameter pair are primitive at \(p\). The reduction of \(\theta\) at an ideal containing \(\alpha\) must be \(ax/y\in\mathbf F_p\). As \(p\nmid\operatorname{disc}(f)\), factorization of the separable reduction identifies **one** such prime, of residue degree one. Its valuation on \(\alpha\) is \(v_p(F(x,y))=v_p(D(x,y))\), which is even. The optional norm filter \([N\delta]\in\{[\pm d e]:e\mid R_0\}\) is therefore valid for necessity; it follows directly from \(F(x,y)=\pm c(x,y) d w^2\). Projectively equivalent conics may repeat in the list.

For each representative solve
\[
 C_\delta:\qquad [\theta^2](\delta\beta^2)=0,\qquad
 [\beta]\in\mathbf P(K)\cong\mathbf P^2 .
\]
It is a smooth conic. Over the splitting field in the three embedding coordinates \(\beta_i\), its equation is \(\sum_i\delta_i\beta_i^2/f'(\theta_i)=0\), by Lagrange interpolation. All coefficients are nonzero. Rational isotropy is decidable by the conic Hasse principle. If soluble, parametrize it by an isomorphism from \(\mathbf P^1\), represented by three homogeneous integral quadratic forms after clearing denominators. Denote the resulting \(K\)-valued quadratic by \(\beta(u,v)\). [Exact rational quadratic form solver](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Vectors__matrices__linear_algebra_and_sets.html#qfsolve)

Write \(\delta\beta^2=A_0+A_1\theta\), and choose \(b>0\) so that \(X=bA_0,\ Y=-abA_1\) are integral quartics. They have no common projective geometric zero: at such a point \(\delta\beta^2=0\), which would force every embedding coordinate of \(\beta\) to vanish. The quadratics parametrizing the conic have no common zero. Thus \(R_\delta=|\operatorname{Res}(X,Y)|>0\). Choose \(b'>0\) clearing the coefficients of \(G=b'N(\beta)\). With \(C=a b^3N(\delta)/(b')^2\), exactly
\[
                     F(X,Y)=C G(u,v)^2 .
\]
The form \(G\) is a separable integer binary sextic. In the split conic the zero of each embedding coordinate cuts out two distinct points, as the other two diagonal coefficients are nonzero. Two different such pairs cannot meet. The conic isomorphism carries those six points back to six distinct zeros of \(G\).

A primitive parameter \(u,v\) gives \(t=\gcd(X,Y)\mid R_\delta\) and primitive pencil input \((x,y)=(X/t,Y/t)\). The normalized denominator is
\[
                  D=\frac{|C|\,G(u,v)^2}{t^3c(x,y)}.                 \tag{1}
\]
Every desired original projective input occurs in one such chart: factor \(\alpha=\delta\beta_0^2\) from the list, parametrize \([\beta_0]\), and observe that \([X:Y]=[x:y]\). Conversely (1) is an actual pencil evaluation at its primitive input for every rational parameter. Scaling the vector \(\beta\) multiplies \(X,Y\) by a common square, and normalization removes it. Multiplying \(\delta\) by a rational scalar leaves its projective map unchanged. In particular the squareclass of the primitive input \(\alpha\) need not equal the representative that generated a particular projective chart.

## Finite local tests and construction

Test the primes dividing \(d C R_\delta R_0\), including numerator and denominator of \(C\). Outside this set the valuation in (1) is even. At a tested prime \(p\), let \(r=v_p(R_\delta)\), \(s=v_p(R_0)\). For the ordinary squareclass condition enumerate pairs \((u,v)\bmod p^{r+s+1}\) with at least one unit coordinate. Compute \(m=\min(v_pX,v_pY)\le r\), then compute
\[
 h=\min_{A\in\{F,P_1,P_2,P_3\}} v_p\!\left(A(X/p^m,Y/p^m)\right)\le s .
\]
The displayed precision determines both integers exactly. Using \(p^m\) instead of the global \(t\) changes primitive local coordinates by a unit, preserving \(h\) by homogeneity. Keep the row if
\[
                     v_p(C)-3m-h\equiv v_p(d)\pmod2 .               \tag{2}
\]
Though \(G\) may vanish at a local parameter, equation (2) is a locally constant extension of its valuation parity. At every rational parameter used globally \(G\ne0\), since \(K\) is a field and \(\beta\ne0\). No unbounded search over larger neighborhoods of local roots is needed.

A conic succeeds if there is a surviving row at every tested prime. The Chinese remainder theorem combines the rows to a globally primitive pair: choose a nonzero first entry \(u\) in the prescribed progression, and choose the second entry by CRT to be a unit at the finitely many primes of \(u\) outside the modulus. Primes of \(u\) inside the modulus already have unit second entry. This proves necessity, sufficiency, and constructive termination. A single successful row also fixes \(t\) and \(c(x,y)\) once one includes all primes of \(R_\delta R_0\).

For the squarefree-root variant enlarge the tested set \(S'\) by all primes up to six, the primes of the prescribed coprimality modulus \(b_0\), and the primes of the content and discriminant of \(G\). Replace (2) by
\[
 v_p(C)+2v_p(G)-3m-h \ \in\
 \begin{cases}
   \{v_p(d)\},&p\mid b_0,\\
   \{v_p(d),v_p(d)+2\},&p\nmid b_0 .
 \end{cases}
\]
It is again a finite residue test. An allowed value \(v_p(G)\) is nonnegative and at most \(\lfloor(v_p(d)+2-v_p(C)+3r+s)/2\rfloor\). If this is negative there is no row; otherwise take modulus exponent larger than this bound and at least \(r+s+1\).

To prove sufficiency at the infinitely many untested primes, take a primitive CRT anchor and extend it to the first column of \(A\in\mathrm{SL}_2(\mathbf Z)\). Set \(e_p=v_p(G(A(1,0)))\) at \(p\in S'\) and \(E=\prod_{p\in S'}p^{e_p}\). Choose \(M\) supported on \(S'\) with each local exponent at least the testing precision and \(e_p+2\). The binary sextic \(G_0(U,V)=G(A(U,MV))/E\) has integral coefficients. At \(p\mid M\) it is congruent to a unit times \(U^6\bmod p^2\): the leading coefficient has valuation zero after division and every other coefficient is divisible by \(M/E\) locally. At \(p\notin S'\) the invertible substitution preserves a separable nonzero sextic modulo \(p\), and at most six projective roots cannot cover \(\mathbf P^1(\mathbf F_p)\). Therefore \(G_0\) has no fixed prime-square divisor. Its characteristic-zero discriminant is nonzero.

Stewart and Xiao's squarefree-values theorem gives \(\gg Z^{1/3}\) distinct squarefree values of \(|G_0|\le Z\). Every squarefree value forces \(\gcd(U,V)=1\) and \(\gcd(U,M)=1\). Hence \(A(U,MV)\) is primitive and projectively congruent to the anchor at the stated precisions. There \(t,c(x,y)\) are fixed and \(G_0\) is a unit at \(p\mid M\). At every other prime the square root of \(D/d\) has exactly the valuation of \(G_0\). Thus (1) gives the requested squarefree root and its required coprimality. Taking \(Z\) a suitable constant times \(\sqrt X\) proves the lower count \(\gg X^{1/6}\). For the ordinary variant use the same proof after choosing any successful anchor and freezing its finite valuations of \(G\), permitting square factors of the root at those primes. The matching upper bound follows because there are finitely many conics and \(t,c\) have finitely many values: \(|G|\ll\sqrt X\) has \(O(X^{1/6})\) distinct represented values by the general separable binary-form theorem. The constants depend on the pencil and the requested conditions. [Squarefree binary sextic values, Theorem 1.1](https://doi.org/10.4171/rmi/1213) · [Stewart and Xiao, general represented integers](https://arxiv.org/abs/1605.03427)

## When the square root is required to be prime

The six projective roots of \(G\) map in pairs, equivariantly under Galois, to the three roots of the irreducible cubic \(f\). Hence \(G\) is either irreducible or has two irreducible cubic factors over \(\mathbf Q\). The case can be read off without computing the sextic. Above \(\theta_i\), restrict to \(\beta=(\theta-\theta_i)(u+v\theta)\). In the other two embedding coordinates \(\theta_j,\theta_k\) the conic on this line has binary coefficients multiplying \((u+v\theta_j)^2,(u+v\theta_k)^2\) equal to
\[
  A=\delta_j(\theta_j-\theta_i)^2/f'(\theta_j),\qquad
  B=\delta_k(\theta_k-\theta_i)^2/f'(\theta_k).
\]
The discriminant of the resulting binary quadratic is
\(-4AB(\theta_j-\theta_k)^2=4f'(\theta_i)\delta_j\delta_k\). Thus
\[
   G\text{ has two cubic factors}
   \quad\Longleftrightarrow\quad
   f'(\theta)N(\delta)/\delta\in K^{\times2}.
\]
Otherwise a root field of \(G\) is \(K(\sqrt{f'(\theta)N(\delta)/\delta})\). The norm of the tested element has squareclass \(-\operatorname{disc}(f)\). Consequently all branches are irreducible if this is not a rational square, in particular for a pure cubic denominator field of discriminant class \(-3\). More precisely a split branch requires \(\delta\in\mathbf Q^\times f'(\theta)K^{\times2}\), and for this projective class the norm condition \(-\operatorname{disc}(f)\in\mathbf Q^{\times2}\) suffices for splitting.

On a split branch the condition \(D=dq^2\) with \(q\) prime has only finitely many parameters and is decidable. Clear constants from the factorization \(G=hG_1G_2\) into integral irreducible binary cubics. For each of the finitely many \(t,c\), equation (1) requires \(|G_1G_2|=kq\) for a fixed positive rational \(k\) (discard nonsquare rational scale factors). If \(k\) is integral then one of the factors divides \(k\) whenever \(q\nmid k\). The finitely many \(q\mid k\) give finitely many additional products. For nonintegral \(k\) a prime \(q\) must clear its reduced denominator and so is fixed. These possibilities reduce to finitely many binary cubic Thue equations with nonzero fixed right-hand sides. Test the resulting pairs directly in the original pencil, including both gcds. An irreducible sextic branch leaves a binary-sextic prime-values problem; the squarefree supply theorem above does not require prime values. [Unconditional computation for the Thue equations](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

## Exact example on the level-nine cusp

Use the established pencil \((x^3+153y^3,\,2x^3-180y^3,\,-54xy^2,\,x^3-63y^3)\) of level nine. For \(\theta^3=63,\delta=1\) the conic equation in \(\beta=A+B\theta+C\theta^2\) is \(B^2+2AC=0\). Take \(\beta=r^2+2rs\theta-2s^2\theta^2\). Then
\[
 X=r^4-504rs^3,\quad Y=-4r^3s-252s^4,\quad
 G=r^6+1260r^3s^3-31752s^6,\qquad X^3-63Y^3=G^2 .
\]
For every primitive \(r,s\), the two normalization factors and the exact squareclass are
\[
 t=4^{[2\mid r]}9^{[3\mid r]}7^{[7\mid r]},\qquad c=9^{[3\mid r]},\qquad
 [D]=\begin{cases}[1],&7\nmid r,\\[7],&7\mid r.\end{cases}
\]
Indeed away from \(2,3,7\), simultaneous vanishing of \(X,Y\) on a primitive pair would force \(r^3=504s^3=-63s^3\bmod p\), giving \(p\mid567\). At each of \(2,3,7\) a unit \(r\) makes \(X\) a unit. Otherwise \(s\) is a unit and the valuations of \(Y\) are exactly \(2,2,1\), respectively, with \(X\) divisible by a higher power. At two the normalized pair has coordinates of opposite parity, so \(F\) is odd. A common prime of the pencil coordinates divides \(216\) by subtracting \(F\) from the first form and using primitivity. At three the denominator is a unit when the normalized \(x\) is a unit; when \(3\mid x\), it has valuation two and every other coordinate is divisible by nine. This proves the formulas. [Original cusp pencil](tangent_forward_secants.md)

At \((r,s)=(3,1)\) the primitive input is \((-159,-40)\) and \(D=37^2\). At \((0,1)\) its denominator is seven although the unnormalized quartic-input value \(F(X,Y)\) is still a square. On the original pencil alone \((x,y)=(-1,1)\) gives \(|F|=64\), but the four coordinates have content two and the exact denominator is \(32\). At thirteen the element 63 is not a cube, so no primitive parameter has \(13\mid D\). The example demonstrates a successful squareclass, a failed prescribed squareclass and both normalization effects. The finite decision procedure and counting theorems above are mathematical proofs. The companion Lean file checks the cusp norm identity, numerical gcds, and residue obstruction, as well as the cubic scaling identity. [Lean checks](FixedPencilSquareclassConics.lean)

# Regular parts and a Runge argument for the Hesse sequence

Let \(n\) be a fixed noncube integer. Write
\[
 A=\mathbb Q[t,s,u]/(t^3+s^3-n-tsu),\qquad K=\mathbb Q(t,s).
\]
The substitution \(u=(t^3+s^3-n)/(ts)\) embeds \(A\) into the Laurent ring. Give \(t,s\) weights \(\rho=(3+\sqrt5)/2,1\), respectively. Use the largest weight of a nonzero term, denoted by \(\nu\), and \(\nu(0)=-\infty\). This extends to \(K\) by subtraction on quotients. Let \(\widehat K\) be its completion for the absolute value \(\exp\nu\).

**Regular part.** Every \(f\in\widehat K\) has a unique \(\pi(f)\in A\) with \(\nu(f-\pi(f))<0\). Moreover, for a Laurent polynomial supported in \([-H,H]^2\) with \(H\ge1\), the regular part is supported in \([-C H,C H]^2\) for an absolute constant \(C\).

**Specialization.** Suppose \(f(Y)\in K[Y]\) is irreducible, but factors over \(\widehat K\) into two polynomials of positive degree. Then for each fixed \(B\), at all sufficiently large integral points with
\[
           L=\log|s|,\qquad |\log|t|-\rho L|\le B,
\]
the specialization of \(f\) has no rational root. Here and below, sufficiently large refers to \(L\). The [exchange construction](Dec29ICN.md) supplies unbounded integral points in such a region.

In particular, if a nonsquare in \(K\) has leading term \(c^2 t^{2a}s^{2b}\), with \(c\in\mathbb Q^\times\) and \(a,b\in\mathbb Z\), its specializations cannot be rational squares there. Indeed dividing by this leading monomial gives \(1+g\) with \(\nu(g)<0\), which has a square root in the completion.

These results rule out certain algebraic corrections to the near-cancellation sequence. They do not restrict an isolated triple of integer cubes. The [earlier common divisor estimate](Dec29ICNGCD.md) is independent, and gives an effective bound for a different obstruction.

## Laurent series and reduction to the two coordinates

Elements of \(\widehat K\) are Laurent series with rational coefficients and finitely many supported exponents above each real weight threshold. Indeed nonzero Laurent polynomials have unique top monomials by irrationality. Inverting the leading monomial and using a geometric series gives the expansion of any rational function. A Cauchy sequence stabilizes above each threshold, and finite truncations approximate any series of the stated type. All operations on these series respect their weights. Every nonconstant regular function has positive weight by the two outer widths in [the common divisor proof](Dec29ICNGCD.md). This gives uniqueness of the regular part and its \(\mathbb Q\)-linearity whenever it exists.

We first clear a pole at \(s=0\). Use slightly more general coordinates \((a,b,v)\) with relation
\[
                   h a^3+b^3+d=abv,\qquad h,d\in\mathbb Q^\times ,
\]
where \(-d/h\) is a noncube, and normalize weights to \(\rho,1\) on \(a,b\). The first application uses \((a,b,v,h,d)=(t,s,u,1,-n)\). Modulo \(b\) the coordinate ring is \(\mathbb Q(\theta)[X]\) with \(\theta^3=-d/h\), where \(a\mapsto\theta,\ v\mapsto X\).

We will show every residue polynomial has a regular lift of weight strictly below one. Once this holds, divide any regular \(P\) by \(b\) by choosing such a lift \(R\) of its residue. Then \((P-R)/b\) is regular and \(R/b\) has negative weight. Repeating clears an arbitrary finite pole order. This works for the second coordinate of any such chart.

## The two lists of lifts

Iterate
\[
  c=bv-ha^2,\qquad v'=cv-hab^2,\qquad
  (a,b,v,h,d)\longmapsto (b,c,v',hd,hd^2).
\]
As \(ac=b^3+d\), the weights of the first two entries keep ratio \(\rho\), and the second weight is multiplied by \(3-\rho\). At any step of second weight \(w\), the trace \(v\) has weight \((2\rho-1)w\) by the equation.

Number the steps starting with \(j=0\) **after** the first exchange. Set
\[
     (x_0,y_0)=(1,0),\qquad (x_{j+1},y_{j+1})=(3x_j-y_j,x_j).
\]
Write \(x=x_j,y=y_j\) and denote the current first, second and trace entries by \(a_j,b_j,v_j\). The residue data in the original chart are as follows. Leading coefficients are given up to a nonzero rational multiple.

| Function | Degree in \(X\) | Leading coefficient | Weight |
| --- | --- | --- | --- |
| \(b_j\) | \(y\) | \(\theta^{y-x}\) | \((3-\rho)x-y\) |
| \(v_j\) | \(x-y\) | \(\theta^{-x}\) | \(\rho(x-2y)-(x-y)\) |

In fact \(b_0,v_0\) reduce to \(-h\theta^2,-h\theta^2 X\). The preceding coordinate \(a_j\) has residue degree at most \(y\), with the zero polynomial allowed. Since \(x>2y\), in both differences defining the next \(b,v\) the product involving the trace has strictly larger residue degree. This proves the table by induction. The weight identities follow from \(\rho^2=3\rho-1\). See [Head](Dec29ICNHead.lean), [Frame](Dec29ICNFrame.lean) and [Items](Dec29ICNItems.lean).

The pairs \((x_j,y_j)\) start at \((1,0),(3,1)\). Consecutive ones generate, by nonnegative integer combinations, all lattice points
\[
                      l>0,\qquad 0\le D<l/\rho
\]
as the pair of rays varies. Indeed for \(l\ge3D\) use the first pair, and otherwise replace \((l,D)\) by \((D,3D-l)\), reducing \(l\) and preserving the sector. The pairs \((x_j-2y_j,x_j-y_j)\) start at \((1,1),(1,2)\) and evolve by \((l,D)\mapsto(D,3D-l)\). Their consecutive cones similarly cover
\[
                      l>0,\qquad l\le D<\rho l,
\]
using the first pair for \(D\le2l\), and otherwise reducing to \((3l-D,l)\). See [Rays](Dec29ICNRays.lean).

Thus products of the \(b_j\) give degree \(D=\lfloor l/\rho\rfloor\), leading power \(D-l\) of \(\theta\), and weight \(l/\rho-D\), including the empty product for \(l=0\). Products of the \(v_j\) give degree \(D=\lfloor\rho l\rfloor\), leading power \(D+l\) modulo three, and weight \(\rho l-D\), for \(l>0\).

At each \(D\ge0\) these lists supply every leading power modulo three. Put \(F=\lfloor\rho D\rfloor\). Use \(l=F+1,F+2\) on the first list. For the missing power, use \(l=0\) if \(D=0\). For \(D>0\), use \(l=F+3\) on the first list if \(F+3<\rho(D+1)\). Otherwise the opposite inequality is strict, and \(l=3D-F>0\) on the second list has \(\rho l-D=\rho(\rho D-F)\in(0,1)\). Its leading power \(D+l\) is congruent to \(D-F\). See [Beatty](Dec29ICNBeatty.lean).

The three powers span \(\mathbb Q(\theta)\). Subtracting rational linear combinations of the selected lifts, starting at the top degree and descending, proves the residue claim. [Lift](Dec29ICNLift.lean) checks this induction, expressed in terms of real growth on a sequence. [Part](Dec29ICNPart.lean) proves division with an error tending to zero from the residue conclusion and a principal kernel, and gives the corresponding geometric series step for rational functions.

## Linear bound on the support

Use polynomials of ordinary total degree and the auxiliary bound \(H_b\) given by the largest value of
\[
        \text{exponent of }v-\text{exponent of }b
\]
in a representative. The bound on a sum is the maximum and that on a product is the sum of the bounds. For the three current entries \(a_j,b_j,v_j\), we have the respective bounds
\[
\begin{array}{c|ccc}
 & a_j & b_j & v_j\\ \hline
 H_b & y & y & x-y\\
 \text{total degree} & x-y & 2x-y & 3x-y .
\end{array}
\]
The initial estimates follow directly from the first exchange. The induction is substitution in the two differences, using \(x>2y\).

For each lift from either list of residue degree \(D\), we may therefore use \(H_b\le D\) and total degree at most \(5D+4\). Indeed \(x_j\le3y_j\) for \(j\ge1\), so \(2x_j-y_j\le5y_j\), and \(3x_j-y_j\le5(x_j-y_j)\) for all \(j\). The exceptional \(b_0\) has degree two and weight \(3-\rho>1/3\), so occurs at most twice in a product of weight below one. Descending through the residue degrees preserves both bounds.

For the other pole, set
\[
  a=tu-s^2,\quad b=t,\quad
  v=(st^2+s^2u-tu^2)/n,\qquad h=-1/n,\quad d=-n.
\]
This is another chart of the same type. Its next exchange is exactly \((t,s,u,1,-n)\), and \(-d/h=-n^2\) is a noncube. Its coordinate weights normalized by dividing by \(\rho\) are \(\rho,1\). Thus lifts modulo \(t\) have weight below \(\rho\) in the original normalization. They have total degree at most \(15D+12\) after substitution and the bound \(H_t\le D\), measuring the exponent of \(u\) minus that of \(t\). For this last assertion the three substituted coordinates have \(H_t\) at most \(0,-1,1\), respectively.

Here are details on the cost of division, in the original coordinates. Given a polynomial of total degree \(M\), normalize its degree in \(t\) below three using \(t^3=n-s^3+tsu\). This increases neither total degree nor \(H_s\). In that normal form an element divisible by \(s\) has every coefficient divisible by \(s\), since the monic equation gives a free basis \(1,t,t^2\) over \(\mathbb Q[s,u]\). Reducing a polynomial modulo \(s\) leaves a residue polynomial of degree at most its \(H_s\), unless zero. Thus subtracting the selected lift does not increase \(H_s\), and dividing by \(s\) increases it by at most one. Through \(k\) such steps the bound is \(M+k\), and total degree stays at most \(5(M+k)+4\). For division by \(t\) use the same argument normalizing the degree in \(s\) instead, with total degree bound \(15(M+k)+12\).

A Laurent polynomial supported in \([-H,H]^2\) can be written with numerator of degree at most \(4H\) over \(s^H t^H\) for positive integral \(H\). Clear each pole in turn. The errors of negative weight remain of negative weight on further division, and the resulting regular part has a representative of total degree \(O(H)\). Substituting for \(u\) brings its support into a box of size \(O(H)\). Every series has only finitely many terms of nonnegative weight, so this also finishes the regular-part assertion for the completion.

## Algebraic series have controlled support

For an exponent \(e=(i,j)\) put \(|e|=|i|+|j|\) and \(w(e)=\rho i+j\). Each algebraic element of \(\widehat K\) over \(K\) has support satisfying
\[
                   |e|\le C_f(1+\max(0,-w(e))). \tag{1}
\]
For a rational function, expand the denominator geometrically after dividing out the top monomial. Each term in the geometric ratio has strictly negative weight, so the norm of its exponent is bounded by a fixed multiple of the weight loss. This is preserved under multiplication of such terms, giving (1) after the fixed shifts in exponents from the numerator and leading monomial.

For an algebraic element \(z\), let \(p\) be its minimal polynomial over \(K\), with \(p'(z)\ne0\). Choose a monomial \(r\) of sufficiently negative weight and then a finite truncation \(z_0\) of \(z\) of sufficient precision. In
\[
    \frac{p(z_0+rY)}{r p'(z_0)}
       =a_0+Y+\sum_{j\ge2}a_jY^j,
\]
all coefficients except that of \(Y\) have strictly negative weight. Indeed the higher Taylor coefficients at close truncations have weights bounded above independently of the truncation, \(p'(z_0)\) has its eventual nonzero leading term, and \(p(z_0)\) can be made arbitrarily small. Also \((z-z_0)/r\) has negative weight. The finitely many rational functions \(a_j\) have (1), and on their strictly negative supports this gives a uniform bound \(|e|\le C(-w(e))\). There is a fixed positive minimum weight loss among their nonzero terms. Iterate \(Y\mapsto-a_0-\sum_{j\ge2}a_jY^j\) starting at zero. The series remain of negative weight and the error from \((z-z_0)/r\) gains at least this minimum loss at each step, by factoring differences of powers. Every term used is a product of supported terms of the \(a_j\), so the same bound holds in the limit. The case of all \(a_j=0\) is immediate. Rescaling and translating proves (1).

## A multiplier giving arbitrary precision

For a fixed finite list of algebraic series \(h_1,\ldots,h_r\in\widehat K\) and a fixed \(M>0\), there exists a nonzero \(A_0\in\mathbb Q[t,s]\) with
\[
       \nu\big(A_0 h_j-\pi(A_0 h_j)\big)<-M\qquad (1\le j\le r). \tag{2}
\]
Take \(A_0\) initially in the span of \(t^i s^k\) for \(0\le i,k\le N\). For each \(j\), terms of \(A_0 h_j\) of weight at least \(-M\) are supported in a box of size \(O_M(N+1)\) by (1). The same support bound holds for the regular part by its linear estimate. To force (2) we impose zero coefficients only in the strip \(-M\le w(e)<0\). For each first exponent there are at most \(\lceil M\rceil+1\) choices of the second. Thus we have only \(O_M(N+1)\) homogeneous rational linear conditions on \((N+1)^2\) rational unknowns. The implicit constants here may depend on the fixed list. Choosing \(N\) sufficiently large gives a nonzero multiplier.

## Specialization proof

Clear denominators in \(f\), getting coefficients in \(\mathbb Z[t,s,u]\) and nonzero leading coefficient \(a\). For degree \(d\), replace \(f\) by \(a^{d-1}f(Y/a)\). This is monic with integral polynomial coefficients, retains the hypotheses, and every original rational root gives an integer root at the points under consideration after multiplying by \(a\). Nonzero fixed Laurent polynomials do not vanish there for large \(L\), by unique leading weight. We may therefore assume \(f\) is monic. There is a constant \(H>0\) such that any integer root \(y\) after specialization has \(|y|\le\exp(HL)\) for large \(L\), by the elementary monic root bound.

Write \(f=f_1f_2\) over \(\widehat K\) with both factors monic of smaller positive degree. Their coefficients are algebraic over \(K\), since they are symmetric expressions in some roots of \(f\). Choose \(M>dH+2\) and apply (2) to the coefficients of both factors. Let \(G_i\in A[Y]\) be formed by taking regular parts coefficientwise in \(A_0 f_i\). Their leading coefficients are \(A_0\), and their degrees are unchanged.

For a large constant \(R\), approximate \(f_i\) by monic Laurent polynomials \(F_i(Y)\) by truncating the coefficients. Ensure that all coefficients of \(f-F_1F_2\) have weight below \(-R\), and all coefficients of \(A_0 F_i-G_i\) have weight below \(-M\). This is possible by convergence in the completion. After specialization and substitution of an integer root \(y\), finite Laurent polynomial bounds give
\[
    |F_1(y)F_2(y)|\ll \exp((dH-R)L),\qquad
    |A_0F_i(y)-G_i(y)|\ll \exp((dH-M)L).
\]
Choose \(R>dH+2|\nu(A_0)|+4\). Then at least one \(G_i(y)\) has absolute value tending uniformly to zero in the sense that the smaller of the two tends to zero. These rational values have a bounded common denominator because the points and \(y\) are integral and \(G_i\) are fixed regular polynomials. Thus at least one vanishes for all sufficiently large such points.

But each \(G_i\) is coprime to \(f\) over \(K\), by irreducibility and the smaller degree. The two nonzero resultants in \(A\) cannot vanish at large points. This contradiction proves the specialization assertion.

The algebraic series, multiplier and resultant arguments in these last three sections are paper proofs. The finite support reduction also uses the elementary degree estimates above on paper. No general point of the three-cubes surface is known to arise from a cover to which this exclusion applies.

## Rational functions on finite covers

The same linear support argument gives a further rigidity result that does not assume factorization at the completion. Let \(J/K\) be a finite extension, \(T\) the integral closure of \(A\) in \(J\), and \(f\in J\). Suppose a sequence of the indicated integral points of the base, with unbounded \(L\), admits rational lifts to \(\operatorname{Spec}T\) on which \(f\) is defined and integer-valued. Then
\[
                               f\in T. \tag{3}
\]
In particular a monic irreducible polynomial in \(K[Y]\) admitting integer roots along such a sequence must have all its coefficients in \(A\). Indeed after restricting the base to a nonempty open set, the normalization in the root field is the cover given by adjoining a root. Every fixed proper closed subset of the base is eventually avoided, by the top weight estimate. The coefficients of a minimal polynomial of an integral element are integral over \(A\) and lie in \(K\), and \(A\) is integrally closed.

To prove (3), choose a \(K\)-basis \(\beta_1,\ldots,\beta_q\) of \(J\) in \(T\). On rational lifts their values have uniformly bounded denominators and size at most \(\exp(HL)\) for some fixed \(H\) and large \(L\). This follows by clearing denominators in monic integral equations over \(A\), then using a monic root bound.

If \(f\notin T\), normality gives a height-one prime of \(T\) on which \(f\) has a pole. Here \(T\) is finite over \(A\), since \(A\) is a finitely generated algebra over a field. The residue field of the prime has transcendence degree one, and some \(h\in\{t,s,u\}\) has transcendental residue there. For every positive \(N\), the \(N^2\) elements
\[
          h^i f^j,\qquad 0\le i<N,\quad 1\le j\le N
\]
are linearly independent over \(\mathbb Q\) modulo \(T\). In a nontrivial combination, the coefficient of the largest occurring power of \(f\) has nonzero residue, and the highest pole cannot cancel.

Expand these elements in the fixed basis. All their rational coefficients are quotients of Laurent polynomials supported in a box of size \(O(N)\). To see this, put the fixed matrix of multiplication by \(f\) and the coordinates of \(1\) over a fixed common denominator, and multiply. In addition, every denominator may be taken to be a power at most \(N+1\) of this same Laurent polynomial. Consequently each coefficient's series truncated to weights \(\ge-M\) has support in a box of size \(O_M(N+1)\). Indeed in the negative-power binomial expansion of the common denominator, after removing its leading term, each use of the remaining ratio loses at least a fixed amount of weight and costs bounded exponent size.

Take \(M>H+1\). As in (2), there are only \(O_M(N+1)\) conditions on a rational combination of the \(N^2\) elements to make each resulting coordinate minus its regular part have weight below \(-M\). For large \(N\) take a nontrivial such combination, and subtract its regular parts times the corresponding \(\beta_r\). What remains is a nonzero element of \(T[f]\), by the pole argument. At the lifts it has bounded denominator, but tends to zero because its rational coordinates have weight below \(-M\) and all \(\beta_r\) grow at most as \(\exp(HL)\). Hence it vanishes eventually. This is impossible since its nonzero field norm is a rational function in \(K\) and is eventually defined and nonvanishing on the base. For this last implication one can also use the minimal polynomial over \(K\) with nonzero constant term and avoid the denominators of its coefficients. This proves (3) on paper.

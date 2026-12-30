# A gap of positive relative length for interpolation degree at most three

**Paper theorem.** There is an absolute \(\epsilon>0\) with the following property. Use the [one-prime centered-row hypotheses](Dec30IXBridge.md) with \(E\) supported on the denominator prime \(p\), and \(\eta_0<2/5\). Suppose the primitive interpolation laws at all sufficiently large balanced powers have degree at most three. Then infinitely many consecutive balanced exponents \(h<h'\) satisfy
\[
                         h'>(1+\epsilon)h .
\]

In particular \(\epsilon\) does not depend on the distance from \(2/5\). This extends the [degree-two result](Dec30IXPencil.md) by a compactness argument. The proof here does not yield a numerical choice of \(\epsilon\). Higher degrees, large gaps, and constructing an appropriate row remain open.

The proof keeps track of the two \(p\)-adic directions in each short basis. A pair of nearby, different degree-three laws forces a quadratic factor of small height. We follow the factors from both ends of an interval carrying one law. If they overlap, they agree, and a stronger divisibility at the far end gives the required restriction on the law.

## Notation and scalar bounds

Write \(B=p^h,\ H=\sqrt B\). We use the scalar obstruction, the lattice
\(\Lambda_B=\{(x,y)\in\mathbb Z^2:y\equiv r x\bmod B\}\), the mark \(s_*x\), and the definition of a balanced power from the [linear argument](Dec30IXBridge.md). In particular we may use \(3/5\) in the scalar obstruction, and the entire prime-to-\(p\) part of a multiplier as the extra divisor. Use a basis matrix \(U\) with \(\det U=B,\ \|U\|\ll_p H\) at balanced powers. All logarithms are to base \(p\), and \(v\) denotes \(v_p\). For polynomials \(v\) is the minimum coefficient valuation. We use coefficient maximum norms and \(\log 0=-\infty,\ v(0)=+\infty\).

For the [primitive construction](Dec30IXJetGap.md) choose a fixed \(\eta\) between \(\eta_0\) and \(2/5\), close enough to \(2/5\) to have \(0<\sigma=3/2-1/(2\eta)<1/4\). In interpolation take the initial degree cutoff \(k\) large enough to have
\[
                 (k+1)\sigma+k(1/2+\sigma)<k.
\]
The primitive coefficient argument there uses only fixed degree, and here we assume the final reduced degree satisfies \(d\le3\). Write \(m=d-1\). In basis coordinates let \(A,D\) be the coprime homogeneous numerator and denominator of degrees \(d,m\), with no common integer content. The denominator has a unit coefficient. Write \(\mathcal L=s_* w_x\) for \(w=U l\), with \(l\) the pair of coefficient variables. Define
\[
   z=\min\{j\ge0:v(A-\mathcal L D)\ge h-j\},\quad
   \bar A=p^z A,\quad \bar D=p^zD,\quad
   F=(\bar A-\mathcal L\bar D)/B.
\]
Thus \(\min(v(\bar D),v(F))=0\). As in the degree-two argument set
\[
 u=\log\|D\|,\quad V=\max(u,\log\|A\|-h/2),\quad
 b=V-u,\quad Z=h/4-V,\quad\gamma=Z-z.
\]
For the actual laws at large balanced powers we have
\[
 \gamma\ge(1/4-\sigma)h-o(h),\qquad
 b\ge0,\quad Z\le h/4,\qquad b\ge(2/3)Z-z-o(h).              \tag{1}
\]
For the last inequality use a bounded coefficient direction with denominator value of size \(\gg\|D\|\) and valuation \(O(1)\). Indeed outside at most \(m\) directions of a sufficiently large fixed menu the valuation is bounded by interpolation, and \(m+1\) of those values control the height. The physical first coordinate is nonzero since the vector has size \(O_p(H)\). At modulus \(p^{h-z}\) use the denominator value as multiplier, adjusting signs, and its prime-to-\(p\) part as divisor. The lift and horizontal cost have logarithms at most \(h/2+V+O(1)\), below \(h-z\) by a fixed proportion of \(h\). The scalar obstruction gives \(h/2+V\ge(3/5)(h-z+u)-o(h)\), proving (1).

At any actual change between consecutive balanced powers the two laws as functions of the **physical** vector have a shared rational direction. The [midpoint comparison](Dec30IXJetGap.md) proves this for the fixed exponents there. For the exponents here one can use the lift (7) of the [linear argument](Dec30IXBridge.md) at the gap midpoint. With the notation \(B'=BPQ,\ P\asymp_p Q\), it satisfies
\[
              G\ll_p B^{1/4}Q^{-1/2},\qquad
              |K|\ll_p B^{3/4}Q^{-1/2}.
\]
In the adapted bases, compare \(\bar A_0 G-\bar D_0 K\) on the left and \(\bar A'_0 G-\bar D'_0 PK\) on the right. The subscript denotes evaluation at the first basis vector. The integers are multiples of \(B,B'\), respectively, and the strict savings in (1) make their sizes \(o(B),o(B')\). A zero denominator value would also give zero numerator, impossible. The first physical vectors differ by the multiplier \(P\), giving the shared direction. This works for all the degrees under consideration.

## Passing to scales on which balanced powers are dense

Suppose the conclusion fails. For each \(n\) select a row for which all sufficiently late consecutive balanced exponents have ratio at most \(1+1/n\). The prime and the strict margin in (1) may depend on \(n\). Choose arbitrarily large integer scales \(N=N_n\) such that there is no nonzero integer linear form of height at most \(p^{.251 h}\) vanishing at \((1,r,s_*)\) modulo \(p^h\) at any integer \(h\) in
\[
                              [N,1.37N].                        \tag{2}
\]
These scales exist by the [linear-form window argument](Dec30IXPencil.md), using \(.251(1+1.375)<3/5\). Choose them far enough out that over \([N/n,nN]\) the row-dependent asymptotics used above apply, all fixed basis and degree constants cost \(o(N)\) in logarithms, and the errors in (1) are \(o(N)\) on bounded ratios of scales. We may take \(N_n\) tending to infinity as fast as needed.

Write \(t=h/N\). Balanced exponents, after division by \(N\), approach every positive real \(t\). Even at an arbitrary exponent with \(h/N\to t>0\), the shortest horizontal vector has logarithmic size at least \(h/2-o(N)\), by inclusion in the lattice of the preceding balanced power.

Hereafter heights, valuations and exponents in limiting calculations are **divided by \(N\)**. We use the same symbols after taking limits. A small integer form means one with logarithmic height \(o(N)\). Two elementary conventions for these calculations are useful.

* A positive limiting valuation means divisibility to an order bounded below by a positive multiple of \(N\). To discuss leading \(p\)-adic coefficients we keep coefficients of limiting valuation zero and reduce the others to zero. For precision, take limits along a fixed free ultrafilter on the indices \(n\). Sequences of \(p\)-adic numbers with nonnegative limiting valuation form a ring. Those with positive limiting valuation form an ideal, and the quotient is a field since each sequence of limiting valuation zero is invertible there. We identify sequences agreeing on a set in the ultrafilter. A vector is normalized before reduction by dividing through by a common power of \(p\) giving minimum valuation zero. Reduction of products is multiplicative. Finite choices can always be fixed on a set in the ultrafilter. One could equivalently pass to subsequences for the finite lists of comparisons.
* We often use \(p\)-adic coordinates on the coefficient lattice,
  \[
                    X=w_x,\qquad Y=(w_y-r w_x)/B .
  \]
  This is a unimodular change over \(\mathbb Z_p\). We call \(Y=0\) the forward direction and \(X=0\) the backward direction. On a shift by \(k\) exponents forward the substitution in these coordinates is \(X\mapsto X,\ Y\mapsto p^kY\). On using the adjugate to shift back it is \(X\mapsto p^kX,\ Y\mapsto Y\).

## A lattice of forms and isolated changes

Put \(L_d=d/2-1/4\). In the physical variables take the lattice \(\mathscr M_d(h)\) of integer forms
\(\mathcal P=P(x,y)-Z_3 G(x,y)\), homogeneous of degree \(d\) and at most linear in the third variable. The defining conditions are
\[
 \begin{split}
 v(G(x,r x+p^h y))&\ge (d-1)h,\\
 v((P-s_* xG)(x,r x+p^h y))&\ge d h .
 \end{split}                                                      \tag{3}
\]
For a balanced \(h\), the local description consists exactly of integral pairs \((\bar A,\bar D)\) with \(\bar A-\mathcal L\bar D\equiv0\bmod B\), using
\[
     G=\bar D\circ\operatorname{adj} U,\qquad
     P=B^{-1}\bar A\circ\operatorname{adj} U .
\]
Indeed composition of the mark with the adjugate gives \(B s_* x\), so the second form is integral. Conversely take \((P,G)\circ U\) divided by \(B^{d-1}\). The same reasoning over \(\mathbb Z_p\) shows that (3) alone forces \(p\)-integrality of rational coefficients with possible denominators powers of \(p\).

At a balanced scale define an excess in height by
\[
 \mu(\mathcal P)=\log\|\mathcal P\|-L_d h
 =\max(\log\|\bar D\|,\log\|\bar A\|-h/2)-h/4+o(N).
\]
Here and in lattice calculations before taking limits we display the unscaled logarithms. The equality follows from the bounds on \(U,U^{-1}\). For the actual graph this is \(-\gamma+o(N)\). For two graph forms in their respective lattices at the same \(h\) the normalized cross
\[
                C=(\bar A_1\bar D_2-\bar A_2\bar D_1)/B
                   =F_1\bar D_2-F_2\bar D_1                         \tag{4}
\]
is integral and has logarithmic height at most \(\mu_1+\mu_2+o(N)\). For actual pairs we can subtract \(\min(b_1,b_2)\) in that bound. Also \(v(C)\ge\min(z_1,z_2)\). In particular if the sum of the two limiting excesses is strictly negative the laws coincide.

There are two useful elementary reductions.

1. A form of nonpositive limiting excess has \(G\ne0\), since otherwise its local numerator is divisible by \(B\) and has height \(<B\). If \(\mathcal P=R\mathcal P_0\) with a nonconstant integral horizontal factor \(R\) of degree \(e\) and an integral quotient, put \(c=v(R(x,r x+B y))\). Then \(p^{c-eh}\mathcal P_0\in\mathscr M_{d-e}(h)\), by (3) and multiplicativity of coefficient valuation. It has no larger limiting excess. Indeed \(\log\|R\|\ge c-eh/2-o(N)\) by composition with \(U\), and the archimedean norm of a product is comparable with the product of norms in bounded degrees. The latter assertion follows by compactness on the two real unit spheres.
2. The actual graph pair is primitive in its lattice along its rational line. This follows away from \(p\) by primitivity and invertibility of the frame there, and at \(p\) by \(\min(v(\bar D),v(F))=0\). A nonzero form defining the same law is a horizontal multiple when its degree is higher. By the preceding reduction and Gauss's lemma, the actual pair then has limiting excess no greater than that of the form.

For \(1\le d\le3,\ 1\le j\le2d+1\), take the successive minima of \(\mathscr M_d(\lfloor tN\rfloor)\) in the Euclidean norm. Denote the limits of their logarithms divided by \(N\), less \(L_dt\), by \(\mu_{d,j}(t)\). These functions are continuous. On increasing \(h\) by \(k\) the lattice shrinks but contains \(p^{dk}\) times the old one. This gives the Lipschitz bounds in the limit and shows that the limits are unchanged along arbitrary balanced scales tending to \(t\). Multiplication by a short horizontal linear form perpendicular to a short vector of \(\Lambda_B\) gives
\[
                   \mu_{3,1}\le\mu_{2,1}\le\mu_{1,1}.
\]
Such a form vanishes at \((1,r)\) modulo \(B\) and costs \(h/2+o(N)\). Actual laws give \(\mu_{3,1}\le0\). Write
\[
                           \mathcal Z=\{t>0:\mu_{3,1}(t)=0\}.
\]

We show that every nonempty subset of \(\mathcal Z\) has an isolated point. At \(t\in\mathcal Z\) let \(d\) be minimal with \(\mu_{d,1}(t)=0\), and \(j\) the number of zero minima at this degree.

First \(j\le2\). Otherwise take three independent forms in that lattice of limiting excess zero. By reduction 1 they have no nonconstant common horizontal factor between numerator and denominator in any one form. Hence the cross of the first two is nonzero. Choose bounded coefficients \(l=(1,i)\) where that cross does not vanish. The three cyclic crosses (4) evaluated at \(l\) are small integers, not all zero. The linear combination of the three forms with these coefficients is nonzero by independence. Both its horizontal components vanish at \(U l\) by the [alternating minor identity](Dec30IXAxisDrop.lean). Thus it has a nonconstant horizontal factor, contradicting reduction 1 and the minimality of \(d\). If the denominator vanishes identically, reduction 1 already gives the contradiction.

Second, points of this same type \((d,j)\) are locally finite near \(t\). There is a strict limiting gap before the next minimum. In a sufficiently small neighborhood of \(t\), for each index \(n\) in a set of the ultrafilter, the first \(j\) minima span the same rational subspace \(V_n\) of the physical coefficient space. Indeed any such short vectors at a neighboring exponent can be put in the original lattice by a factor of at most \(p^{d|h-h_0|}\), where \(h_0=\lfloor tN\rfloor\). Choosing the neighborhood small relative to the gap leaves the vectors strictly below the next minimum at \(h_0\). They are independent, so they span \(V_n\).

The sum of the first \(j\) logarithmic minima there differs by \(O_d(1)\) from the logarithmic covolume of \(\mathscr M_d(h)\cap V_n\), by Minkowski's second theorem in that subspace. This covolume in turn is the covolume of the fixed lattice \(V_n\cap\mathbb Z^{2d+1}\) times an index. To compute it, choose a basis of the fixed lattice. In (3), before the substitution \(y\mapsto p^h y\), the coefficient functionals on this basis are fixed \(p\)-adic rows \(\ell_i\), required to have value divisible by \(p^{a_i h}\) with \(0\le a_i\le d\) integral. Append the identity rows with \(a_i=0\). The logarithm of the index is
\[
          \max_{|I|=j}\left(h\sum_{i\in I} a_i
                                  -v(\det(\ell_i)_{i\in I})\right).
\]
Indeed the rows \(p^{-a_i h}\ell_i\) span the dual of the constrained lattice over \(\mathbb Z_p\). The formula now follows by elementary divisors, and no other primes affect the index.

Taking limits, the sum of the first \(j\) excesses is locally the maximum of a bounded number of affine functions, of slopes integers minus \(j L_d\). One can absorb the fixed covolume into the intercepts and take limits of the latter, discarding limits \(-\infty\). None tends to \(+\infty\) by the bound at \(t\). None of the slopes is zero since \(j\) is one or two. Thus there are only finitely many zeros of this sum in the neighborhood, proving the second assertion.

There are finitely many types. If a nonempty subset had no isolated point, take a point in it and a neighborhood meeting its type only at that point. Inside this neighborhood one can take a smaller open interval still meeting the subset but missing that point. Repeating would exclude every type. This proves the stated property of \(\mathcal Z\). [Lean verifies the nonintegral slopes, the finiteness step for affine functions, and this argument with finitely many types](Dec30IXAxisRank.lean). In particular its complement is dense. If \(\mathcal Z\) has an accumulation point in an open interval, the accumulation points there form a subset of \(\mathcal Z\), so one such point is isolated among them. On at least one side of it there are then arbitrarily long strings of consecutive isolated points of \(\mathcal Z\), with no other points of \(\mathcal Z\) between them.

## Unchanged laws on intervals

On any compact subinterval of a connected component of the complement of \(\mathcal Z\), the actual law is fixed in physical coordinates for indices in a set of the ultrafilter. Indeed the first minimum has strictly negative limiting excess, locally uniformly. By (4) the corresponding form defines the actual law at every balanced exponent there, and by reduction 2 the actual graph has a strict negative margin itself. The same-cross argument applies at neighboring balanced exponents by (3), since moving \(o(N)\) steps costs \(o(N)\). Equivalently, a failure somewhere on the compact subinterval would give a limiting point and contradict the strict margin there. We call each such component a run. We can use a law at an interior point to describe it. The degree and the physical law agree with those at every other fixed interior point in this sense.

Here is the valuation formula on a run. From an initial frame, use the normalized pair \((\bar D,F)\) above. For a forward displacement \(x\) in scaled exponents write
\[
              q(x)=v(\bar D(X,p^xY)),\qquad f(x)=v(F(X,p^xY)).
\]
The notation \(p^x\) in limiting formulas means a power with exponents divided by \(N\) tending to \(x\). Equivalently these are minima of the limiting coefficient orders plus the index of \(Y\) times \(x\). Set
\[
                    \lambda=d/2-3/4,\qquad L_d=m-\lambda .
\]
To renormalize the pair at the later frame, divide the transported \(\bar D,F\) by \(p^c,p^{c+x}\), respectively, with \(c=\min(q(x),f(x)-x)\). This follows by composition of the physical law with the basis change, using the new modulus in the definition of the residual. The integer scale version uses the actual valuations in \(c\). The numerator \(\bar A\) is divided by the same factor as \(\bar D\). The congruence for the residual gives \(p\)-integrality of the new numerator, and the frame change is invertible at other primes. Therefore this is the primitive normalization along the line in the new lattice. Since the archimedean basis change and its inverse have sizes \(p^{x/2},p^{-x/2}\) in limiting exponents, \(b\) is constant and
\[
 \begin{split}
 \gamma(x)&=\gamma(0)+\min(q(x)-\lambda x,\ f(x)-(\lambda+1)x),\\
 z(x)&=q(x)-\min(q(x),f(x)-x).
 \end{split}                                                       \tag{5}
\]
The same formula extends to shifts of either sign by homogeneity, or by using the reverse substitution with the adjugate.

In particular \(\gamma\) is concave and piecewise affine. Put
\[
                         \Phi=(Y\bar D,F)
\]
in \(p\)-adic variables. Both entries have degree \(d\). At a displacement \(x\), the unnormalized entries undergo the **same** substitution and are divided by the same power \(p^{c+x}\). The possible slopes of \(\gamma\) are \(L_d-j\), where \(j\) is the exponent of \(X\) in a term of \(\Phi\). The formulas also show that two separate runs cannot have the same physical law. Indeed its positive margin at two interior points would persist at all intermediate scales by concavity, contradicting the presence of a zero of \(\mu_{3,1}\). The argument uses that multiplication by horizontal forms bounds \(\mu_{3,1}\) above by the excess at the degree of the law.

Every run has finite endpoints \(0<a<a+E<\infty\). In fact (1) gives
\[
                  \gamma(t)\le b+t/12
\]
since \(z\le t/4-\gamma\). On a run extending to infinity, positivity of \(\gamma\) and the finite set of slopes would force eventual slope at least \(1/4\), a contradiction. At a left endpoint zero we would have \(b=0\) by \(0\le b\le t/4\), again impossible for a positive piecewise affine function starting at zero with the indicated slopes. At either endpoint of a run, \(\gamma=0\) by continuity and the definition of \(\mathcal Z\).

The formulas at a run endpoint refer to the transported law, normalized in a balanced frame approaching the endpoint. We may take the first or last actual balanced exponent carrying the law in that run. More explicitly, choose one interior occurrence and extend the consecutive block containing it as far as possible. Its scaled left and right ends tend to the run endpoints. They cannot go a positive distance into a different run, and every open interval meets a run. Physical laws cannot return within bounded ratios of scales in the original rows at sufficiently large exponents. To see this last assertion use (5) before taking limits. At the two occurrences the margin is bounded below by \((1/4-\sigma)h-o(h)\) in that row. Concavity up to the bounded archimedean frame constants gives a strict margin at intervening balanced exponents. The cross comparison then identifies the intervening laws as well. This also explains why blocks of microscopic length that may lie between runs do not affect their endpoint formulas.

Since \(\gamma>0\) in the interior, the leading reduction of \(\Phi\) satisfies
\[
 \begin{array}{ll}
 \text{at the start of a run} & j<L_d\text{ for every active }X^jY^{d-j},\\
 \text{at the end of a run} & j>L_d\text{ for every active }X^jY^{d-j}.
 \end{array}                                                       \tag{6}
\]
Indeed an [active index with the wrong slope](Dec30IXAxisDrift.lean) would make \(\gamma\) negative on the interior side. If at either endpoint the leading pair has constant projective direction with nonzero first entry, then \(b>0\). In that case the active terms in the second entry are a subset of those in the first. The first entry thus continues to attain the minimum on a short interval on the interior side, giving \(z=0\) there. This contradicts (1) if \(b=0\). For degree three at a terminal endpoint it suffices that the first entry is active. Its only possible index there is \(j=2\), the least allowed index, and this index controls the minimum immediately to the left.

## Small factors and the impossibility of a descent from degree three

At an isolated point of \(\mathcal Z\), the laws \(P_1,P_2\) of the two facing runs give a nonzero small cross \(C\) of degree \(d_1+d_2-1\) by (4). We use \(P_i\) here to denote laws, with their normalized local pairs understood. We can transport either endpoint law by \(o(N)\) steps to a single common frame. The powers used for normalization change by \(o(N)\), so limiting heights, valuations in the \(X,Y\) coordinates, and the active indices in (6) are unchanged. In particular the leading reduction of \(C\) is nonzero, and
\[
                           \min(b_1,b_2)=0 .                       \tag{7}
\]

We record some elementary facts about small integer forms in the basis coefficients.

* All primitive irreducible factors over \(\mathbb Q\) are small by the archimedean product bound. Each such factor has nonzero leading reduction, and its reduction is squarefree. Different irreducible factors have no common projective zero in their leading reductions. Indeed a nonzero resultant or discriminant is an integer of logarithmic size \(o(N)\), so has limiting valuation zero. A unimodular \(p\)-adic change of variables preserves this. One may also check squarefreeness with the partial derivatives since the residue field of the limiting valuation has characteristic zero.
* A small rational linear factor cannot vanish in leading reduction at either of the two directions \(X=0,\ Y=0\). Its integral root vector in the coefficient lattice would have size \(p^{o(N)}\). At \(Y=0\) its physical image would have size \(p^{h/2+o(N)}\) and belong to \(\Lambda_{p^{h+k}}\) for some \(k\gg N\), a contradiction. At \(X=0\) both physical coordinates would be divisible by \(p^k\) for some \(k\gg N\), which we take less than \(h/2\). Dividing gives size \(p^{h/2-k+o(N)}\) in \(\Lambda_{p^{h-k}}\), also impossible.
* Consequently if the leading reduction of a small form is divisible by \(X^e\), a single irreducible factor of degree at least two occurs in the original form to multiplicity at least \(e\). The same holds with \(Y\).

One can also phrase the last step using the field of small rationals, defined by sequences of fractions with numerator and denominator of logarithmic size \(o(N)\), modulo agreement on a set in the ultrafilter. It embeds in the leading residue field since every nonzero such fraction has limiting valuation zero. The two directions in the original coefficient frame have no representatives over the small field. In an affine chart containing them, a double zero of a small polynomial therefore forces the square of the minimal polynomial. [Lean proves this fact in characteristic zero, the degree bound for quintics, and the assertion that the other irrational zero must lie on the same quadratic](Dec30IXAxisRoot.lean). A polynomial factorization over the small field gives a factorization of the original sequences on a set in the ultrafilter by clearing denominators. Conversely any rational factors of the original polynomials have small primitive representatives by the product bound.

Suppose the left law has degree three. By (6) both \(\bar D_1,F_1\) in leading reduction are divisible by \(X^2\). Thus \(C\) has an irreducible factor of degree at least two occurring at least twice. This excludes degree one on the right. In degree two on the right, \(C\) is a scalar times \(Q^2\) for an irreducible quadratic \(Q\).

In the latter case **any third critical law** \(P_3\) of degree at most three in the same frame has
\[
                              Q^2\mid C_{23}.                       \tag{8}
\]
Here critical means of limiting excess zero, and \(C_{ij}\) denotes (4). To see this, let \(V_i=(\bar D_i,F_i)\), and use the identity
\[
                     V_1 C_{23}-V_2 C_{13}+V_3 C_{12}=0 .
\]
At the backward direction \(X=0,\ Y=1\), the leading value of \(V_1\) is zero, whereas that of \(V_2\) is nonzero since a degree-two right law has only \(j=0\) in (6). Also the reduction of \(Q\) vanishes there. Reducing the identity gives that \(C_{13}\) vanishes there in leading reduction. By the small-factor facts \(Q\) divides \(C_{13}\), including trivially when \(C_{13}=0\). Then it divides \(C_{23}\) by the same identity and coprimality of the original numerator and denominator of the first law. For that divisibility one can use the identical relation with the rational pairs \((\bar D_i,\bar A_i)\). Divide the relation by \(Q\) and repeat. All the nonzero quotients used are still small, taking primitive \(Q\) and using Gauss's lemma. This proves (8). [Lean checks the two applications of the divisibility test, under the vanishing and detection hypotheses on the evaluation map, and the rational-root obstruction for quartics](Dec30IXAxisDescent.lean).

Now take \(P_3\) to be the actual law immediately before the first occurrence of \(P_2\) in the right block. Its limiting excess is zero since the limiting scale belongs to \(\mathcal Z\). Its cross with \(P_2\) is nonzero of degree at most four with a rational zero by the midpoint comparison. This is incompatible with (8). In particular the argument allows microscopic intervening laws at the change.

We have proved that a degree-three run cannot be followed across an isolated point by a lower degree. We will also use a version at a right endpoint \(t\) that is an accumulation point from the right. If there are starts of runs of degree one or two arbitrarily close on that side, the same impossibility holds. For degree one use the cross with the degree-three law. For degree two take the law just before the start as the third law again. In detail, choose the lower-degree starts tending to \(t\), and use a diagonal choice of balanced exponents tending to \(t\) in the original rows. At each such start the minimum coefficient order of \(V_2(0,1)\) divided by \(N\) tends to zero, so the diagonal choice can preserve this property. One can require the errors in the start scale and this order to be below \(1/k\) at the \(k\)-th selected start, increasing \(k\) as slowly as needed. The first law is transported \(o(N)\) steps from \(t\), keeping the vanishing of its leading value at the backward direction. All three laws are critical by continuity. The divisibility contradiction is unchanged.

## Quadratic factors at degree-three changes

Consider now a finite string of consecutive isolated points with degree three on both sides throughout. At each such change the cross has degree five. As above it has the shape
\[
                              C=c Q^2 J,                           \tag{9}
\]
where \(Q\) is an irreducible quadratic and \(J\) a linear form, primitive and small. In leading reduction \(Q\) is proportional to \(XY\). Indeed the backward factor \(X\) is already known. At the forward direction the right law has \(j\le1\) in (6), so \(Y\) divides both \(\bar D_2,F_2\) in leading reduction. This factor cannot come from \(J\). Thus \(J\) has nonzero leading values at both directions. When comparing \(Q\)'s in different frames we mean equality up to rational scalars after passing to **physical** horizontal coordinates.

For one degree-three run between changes, use the interval \([0,E]\) starting at its first endpoint. Denote the incoming and outgoing quadratics by \(Q_-,Q_+\). In the respective \(X,Y\) coordinates let
\[
 x=\min(E,v(Q_-(1,0))),\qquad y=\min(E,v(Q_+(0,1))).
\]
These are positive scaled orders. At distance \(t\) into the run the contents of \(Q_-\) under the forward substitution and of \(Q_+\) under the reverse one are \(\min(t,x)\) and \(\min(E-t,y)\), respectively, by the term \(XY\). Contents below mean minimum coefficient valuations.

A small quadratic stays small in the forward frame after primitive normalization precisely as long as \(t\le x\). Indeed a basis change over the displacement \(t\) costs \(t\) in the logarithmic height of a quadratic, with equality up to the vanishing frame errors by the inverse norm bound. The content just computed is removed. No new content away from \(p\) can occur. The identical statement holds in reverse. If \(Q_-\) and \(Q_+\) are the same physical quadratic, it therefore stays small throughout the run. Its leading reduction is proportional to \(XY\) in every interior frame, by the two endpoint directions and the strict interior distances. If they differ, then
\[
                                 x+y\le E .                         \tag{10}
\]
Otherwise there is an interior scale strictly inside both indicated intervals. Both primitive forms there would be small, both with leading reduction proportional to \(XY\), contrary to their nonzero resultant.

We claim that **every degree-three run between two such changes has \(b>0\)**. Assume \(b=0\). The terminal observation after (6) shows \(z(E)>0\). At the outgoing change the leading cross is therefore \(F_{\rm end}\bar D_{\rm next}\) up to sign. By (9) it has order exactly two in \(X\), and \(F_{\rm end}\) has order at least two there. Hence the following denominator \(\bar D_{\rm next}\) has unit leading value at \(X=0\).

Now \(q(E)=3E/4+z(E)>3E/4,\ f(E)\ge7E/4\) by (5) and the zero endpoint margins. Thus at the end the transported incoming cross has content
\[
                          2x>3E/4 .
\]
Here the equality for the content follows from (9), since the linear factor has nonzero leading value at the forward direction. The strict inequality follows from the two terms in (4). In reverse, at the start the transported outgoing cross has content
\[
                          2y\ge5E/4 .
\]
Indeed in transporting the terminal pair of this run back to the start, both \(\bar D,F\) become the initial pair times a scalar of valuation \(5E/4\), up to vanishing errors in the scaled orders. For \(\bar D\) this follows by homogeneity of degree two and the normalization \(c=3E/4\) in (5). For \(F\) use degree three and \(c+E=7E/4\).

These two comparisons violate (10), so the quadratics are the same and \(y=E\). Thus the last comparison is strict. Divide the reversed cross by the common power in the transported pair, of valuation \(5E/4\), and take leading reduction in the initial frame. The following pair \(\bar D_{\rm next},F_{\rm next}\), under the reverse substitution by \(E\), reduces to \(c_0 Y^2,c_1 Y^3\), with \(c_0\ne0\) by the backward value above. The strict comparison gives
\[
                    c_0 F_{\rm start}=c_1 Y\bar D_{\rm start}
                   \quad\text{in leading reduction}.
\]
Thus the first entry of \(\Phi_{\rm start}\) is active and the projective direction is constant. By (6) and (1) this is impossible for \(b=0\). This proves the claim. [Lean checks the price and coverage arithmetic and the resulting contradiction for the leading coefficients](Dec30IXAxisPrice.lean). In its notation the initial entries of \(\Phi\) are \(Y^2(uX+vY),Y^2(sX+tY)\), and the fee hypotheses follow from the active-index argument following (6).

## End of the proof

By (7), two consecutive runs cannot both have \(b>0\). Thus there is no string of three consecutive isolated changes with all four runs of degree three. We show that there are no degree-three runs at all. From any such run, go to its right endpoint. If isolated, the next run also has degree three by the impossibility of a descent. This cannot continue for three steps. Hence one reaches a degree-three run with a right endpoint that is an accumulation point from the right. Every sufficiently small interval on that side contains arbitrarily long strings of consecutive isolated points, by the property of \(\mathcal Z\) proved above. Such strings contain starts of lower-degree runs. This contradicts the accumulation-point version of the descent argument.

For any remaining run of degree two the leading initial denominator is active. Indeed at the start take a facing run on the left if there is one. If there is none, take ends of runs from the left approaching that start, using a diagonal choice as in the descent argument. All these runs now have degree at most two. The cross has degree at most three and is small and nonzero. A zero leading denominator on the right would force \(Y^2\) in that cross by (6), impossible by the small-factor facts. Thus \(z(0)=0\), and \(b>0\) since \(j=0\) is the only allowed index at the start in degree two.

Finally every such degree-two run \([a,a+E]\) has \(E\le a/3\). We recall the short [degree-two calculation](Dec30IXPencilInterval.lean). Write \(q=q(E)\). Then \(q(t)=\min(t,q)\) and (5) gives \(E/4\le q\le E,\ f(E)\ge5E/4\). The three coefficient orders of \(F\), starting with \(X^2\), are therefore at least \(5E/4,E/4,0\). In particular \(f(q)\ge E/4+q\). At \(t=q\) the height variable \(Z\) in (1) is \(3q/4\) and \(z\le q-E/4\), giving \(b\ge E/4-q/2\). At the start write \(\rho=v(\operatorname{Res}(F,\bar D))\). Evaluating at a primitive \(p\)-adic root of the linear denominator gives \(\rho\ge f(q)\), since its \(Y\) coordinate has order at least \(q\). On the other hand the nonzero integer \(\operatorname{Res}(\bar A,\bar D)\) has order \(a+\rho\) and logarithmic size at most \(5a/4-2b\), by the zero initial margin. Thus
\[
                       3E/4\le \rho+2b\le a/4 .
\]

There can be no linear run meeting the interior of (2) in scaled coordinates, since its physical form satisfies (3) and has limiting logarithmic height at most \(t/4\). Every isolated point there would therefore have two facing degree-two runs with positive \(b\), contradicting (7). As every nonempty subset of \(\mathcal Z\) has an isolated point, the entire open interval \((1,1.37)\) lies in a single degree-two run. This contradicts its length bound and proves the theorem.

## Verification scope

This is a paper argument. The preceding [degree-two work](Dec30IXPencil.md) includes Lean proofs of the degree-two interval arithmetic and several algebraic steps in the linear and quadratic comparisons. The six Lean modules linked here with the Axis prefix verify the indicated finite statements. The interpolation, limiting arguments, conversion of the arithmetic data to the hypotheses in the modules, lattice geometry and assembly of the theorem are not claimed as Lean proofs.

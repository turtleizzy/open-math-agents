# A finiteness theorem for consecutive powers in the total

Fix a positive integer \(e\) prime to three. Consider
\[
 \mathcal E_e=\{L\in\mathbb Q^\times\mid
   x+y+z=u+1,\quad x^3+y^3+z^3=L/u^e
   \text{ for some }x,y,z\in\mathbb Q(u)\}.
\]

**Theorem.** For every such \(e\), the set \(\mathcal E_e\) is finite.

An example for even **one** \(e\) would suffice for the following conclusion. At every fixed nonzero integer \(n_0\) there would be infinitely many rational triples with cube sum \(n_0\) and integer total. Indeed choose \(u_0\ne0\) rational so that \(n_0 u_0^e/L=w_0^3\), possible since the exponent \(e\) is invertible modulo three. Take \(u=u_0 k^3,\ w=w_0 k^e\). For sufficiently divisible integers \(k\) avoiding the finitely many poles, multiply the triple by \(w\) to get the required level and integral total \(w(1+u)\). The theorem does not decide whether any \(\mathcal E_e\) is nonempty, and does not address integrality of all three summands.

In particular take an indeterminate level \(n\), and require the total
\[
                    x+y+z=A n^j + B n^{j+1},\qquad A B\ne0
\]
with rational coefficients. For any fixed \(j\in\mathbb Z\), only finitely many normalized parameters can give a rational formula of cube sum \(n\).

* For \(j\ge1\), divide by \(A n^j\) and take \(u=Bn/A,\ e=3j-1,\ L=B^e/A^{e+3}\).
* For \(j\le-1\), divide by \(B n^{j+1}\) and take \(u=A/(Bn),\ e=-3j-2,\ L=A^e/B^{e+3}\).
* For \(j=0\), see the [affine nonexistence result](affine_total_sections.md).

The case \(e=1\) is the [reciprocal theorem](Dec26RSReciprocalTotal.md), whose proof also uses three-descent. Here we handle **every \(e\ge2\)** prime to three by two-descent alone. The main step is to show that certain covers parametrizing nonzero two-torsion classes have all geometric components of genus greater than one. We give the monodromy calculation explicitly. A [short script](Dec26RSBinomialChecks.py) checks three finite counts in this paper argument.

## 1. A family of trigonal curves

Put \(d=e+3\), \(S=u+1,\ N=L/u^e\), and
\[
 F(X,S)=2X^3+(S-2X)^3,\qquad
 g(u)=u^e(u+1)^3,\qquad c=g(-e/d).
\]
Omit the two parameters \(L=c,c/9\) as well as zero. Let \(C_L\) be the smooth projective model of
\[
                         u^e F(X,1+u)=L.                              \tag{1}
\]
The degree-three projection to \(u\) is totally ramified at zero by the equation and \(3\nmid e\). There are \(2d\) further simple branch points at \(g(u)=L,9L\). Indeed \(F(X,1)\) has critical values \(1,1/9\), and at \(u=-1\) the three roots remain distinct. The excluded values ensure that all the indicated branch points are distinct. The genus is \(d-1\).

In coordinates \([X:u:W]\) the plane equation is \(u^e F(X,W+u)=L W^d\). At \(W=0\) the three points \(P_i\), \(1\le i\le3\), on the lines of \(F\) are smooth. At \(P_0=[1:0:0]\), the unit \(F(1,W+u)\) can be absorbed locally in \(u^e\), giving \(u_{\rm loc}^e=L W^d\). This gives one point on the normalization, again called \(P_0\), since \(e,d\) are coprime. In particular these curves form a smooth proper family after simultaneous normalization over the open \(L\)-line. The local description gives the simultaneous normalization analytically or étale locally by taking roots of units.

The group of the total plane has Weierstrass equation
\[
             Y^2=Z^3+(S Z+K/2)^2,\qquad K=(S^3-N)/3 .
\]
As in [the reciprocal argument](Dec26RSReciprocalTotal.md#normalization-and-the-two-division-quartic), a triple requires positive rank over \(\mathbb Q(u)\) by specialization at infinity. The two-division field is \(\mathbb Q(C_L)\) via \(\theta=-(S-X)^2\), and the two-descent function \(Z-\theta\) has even divisor. At zero the single place of residue degree one suffices, at infinity rescale \(Z,\theta\) by \(u^{-2}\), and elsewhere use the simple branching just established with the square norm, exactly as in that argument. Thus we require a **nonzero rational class** in \(J(C_L)[2]\).

## 2. The space on which to compute monodromy

Use the alternating Weil pairing, in additive notation over \(\mathbb F_2\). Over \(\mathbb C\) identify the two-torsion with first homology modulo two and the pairing with intersection. If \(d\) is odd take \(V=0\). If \(d\) is even let
\[
                     V=\left\langle (d/2)[P_i-P_0]\right\rangle .
\]
Each difference has order dividing \(d\) by the ratio of the corresponding linear factor of \(F\) and \(u\). Also \(\sum_i [P_i-P_0]=0\) by \(W/u\), since \(W\) has order \(e\) at \(P_0\).

In fact the differences have exact order \(d\). Make the change \(t^d=1/L,\ U=tu,\ B=tX\), giving
\[
                    U^e F(B,U+t)=1 .                                 \tag{2}
\]
At \(t=0\) the smooth projective model is the cyclic cover
\[
                U^d f(a)=1,\qquad f(a)=F(a,1),\qquad a=B/U,            \tag{3}
\]
with total ramification at the three roots of \(f\) and at infinity. The plane model normalizes in this family as in (1), with the same local coordinates at infinity and with smooth affine central fiber. The marked points \(P_i,P_0\) specialize to the points over these three roots and infinity, respectively. If \(m(P_i-P_0)\) were principal on (3), its defining function would be an eigenfunction for the cyclic group, so of the form \(U^b R(a)\). Its order at another finite branch point forces \(b\equiv0\bmod d\). Hence \(d\mid m\). This calculation on (3) proves the order assertion on the family by local constancy of torsion.

Thus when \(d\) is even the three indicated nonzero classes sum to zero and span a plane. They are conjugate over \(\mathbb Q\), since the three roots of \(2X^3+(1-2X)^3\) are conjugate. At any rational \(L\) a rational two-torsion class pairs equally with all three, hence trivially by their sum, and \(V\) itself has no nonzero rational vector. It is therefore enough to study the local system
\[
      \mathcal H=V^\perp/(V\cap V^\perp),\qquad n_*=\dim\mathcal H.
\]
Every required rational class gives a **nonzero** rational vector in this quotient. The construction is defined over \(\mathbb Q\) and the pairing on the quotient is nondegenerate.

For \(4\mid d\), \(V\) is totally isotropic. Indeed the fourth-order classes \((d/4)[P_i-P_0]\) are defined over the splitting field of \(X^3-2\), which has unique quadratic subfield \(\mathbb Q(\sqrt{-3})\). Their fourth Weil pairings lie in that field, hence are signs. Squaring gives trivial second pairings of their doubles. For \(d\equiv2\bmod4\) we will see that \(V\) is nondegenerate. The resulting dimensions are
\[
 n_*=\begin{cases}
        2d-2 & d\text{ odd},\\
        2d-4 & d\equiv2\bmod4,\\
        2d-6 & 4\mid d .
     \end{cases}                                                       \tag{4}
\]

## 3. Vanishing cycles as chords

The four punctures of the base are \(0,\infty,c,c/9\). At the two finite nonzero punctures there is one ordinary node each. This follows from the simple critical points of \(g\) and \(f\) in \(g(u) f(X/(u+1))=L\). The local actions are [Picard–Lefschetz transvections](https://nsalter.science.nd.edu/expository-notes/cuernavacalectures.pdf#page=14)
\[
                    T_v(w)=w+\langle w,v\rangle v.
\]
At infinity the action is the deck shift of (3), up to inversion. Write \(S_0\) for \(U\mapsto\exp(2\pi i/d)U\).

To calculate the pairing of the two vanishing cycles and their translates, we can replace \(f\) over \(\mathbb C\) by \(f(a)=a^3+3a\), and \(F\) by its homogenization. Indeed the locus of cubics with nonzero leading coefficient, distinct roots and distinct simple critical values is a connected complex open set. The two moving finite nonzero punctures remain distinct, and the above compactifications and normalizations work throughout. Transport along a path in this open set identifies the homology and its monodromy, with generators transported on the punctured base. Equivalently use local triviality of a proper smooth submersion along the path, moving the two simple node values by an isotopy. The marked subspace is preserved since the three finite roots vary without collision.

The new critical values of \(f\) are \(\pm2i\). The arcs on the \(a\)-sphere
\[
       a=x\pm i\sqrt{1+x^2/3},\qquad -\infty<x<\infty
\]
run from infinity back to infinity through \(\pm i\), mapping out the rays \(f=\pm i r,\ r\ge2\). Let \(E_j^\pm\) be their lifts to (3), labelled by
\[
                  \arg U=(2\pi j\mp\pi/2)/d,\qquad j\bmod d .
\]
Both ends of each lift are at the unique point above infinity. The two orbits of vanishing cycles are
\[
             A_j=E_j^++E_{j+3}^+,\qquad B_j=E_j^-+E_{j+3}^- .          \tag{5}
\]

Here is the verification of (5). In (2) take \(a=B/(U+t)\). For either sign follow the ray \(t^d=s/(c(\pm2i))\) from small positive \(s\) to \(1\). Along the corresponding arc with \(2\le r\le2/s\), the equation in \(w=U/t\) is
\[
                      w^e(w+1)^3=c\,\frac{2}{sr}.
\]
At the two ends \(r=2/s\) the roots coalesce at \(-e/d\), and in the interior the two sheets coming from this critical point are conjugate. They remain distinct and nonreal there since there are no further critical values along that half-line beyond \(c\). Their union over the truncated arc gives a circle collapsing to the ordinary node as \(s\to1\), the local vanishing cycle. On the upper sheet
\[
                      e\arg w+3\arg(w+1)=e\pi
\]
by continuity from the critical point. Thus for fixed finite \(r\) the two arguments of \(w\) tend to \(\pm e\pi/d\) as \(s\to0\). The limiting sheets differ by three steps in the \(U\)-label. The middle of each arc over bounded \(r\) therefore tends to the indicated lifts. The parts over large \(r\) are contained in a small disk about \(P_0\) as \(r\to\infty,\ s\to0\). Indeed \(U^e(U+t)^3=1/f(a)\) forces \(U\to0\) and (2) then forces \(B\) unbounded. The normalization has only one point there. Changing the connections within that disk does not change homology. This proves (5) up to independent initial choices of labels. Conjugation by \(S_0\) supplies all shifts. The two rays from infinity to the critical values, with a path near infinity to a common base point, give generators about both nodes.

Near \(P_0\) on (3) take \(a=z^{-d},\ U=z^3(1+3z^{2d})^{-1/d}\) with unit root of residue one. Measure the argument of \(z\) in units \(2\pi/d\), and write \([j]\) for the integer residue satisfying \(3[j]=j\bmod d\). The four sets of ends are
\[
\begin{array}{c|cc}
 E_j^+ &[j]-1/12 &[j+1]-5/12\\
 E_j^- &[j]+1/12 &[j-1]+5/12 .
\end{array}
\]
This follows from the endpoint arguments \(\pi/6,5\pi/6\) and their negatives in the \(a\)-plane. Away from the disk the lifts are disjoint. Consequently intersections are given by alternation of chord endpoints modulo two. For the two chords of \(A_0\) one counts endpoints in the two intervals of length one beginning at \(-1/12\) and \([1]-5/12\), with overlapping intervals counted modulo two. For a repeated chord shift its first end slightly forward and its second slightly backward, giving zero self-intersection. This gives \(A_0\cdot E_j^+\) equal to the indicator sum for \(j=0,1,2,3\), and \(A_0\cdot E_j^-\) for \(j=0,2\). Hence, with repetitions counted modulo two,
\[
 \begin{aligned}
 A_i\cdot A_j=B_i\cdot B_j&=\sum_{h=\pm1,\pm2,\pm3}\mathbf1_{j-i=h},\\
 A_i\cdot B_j&=\sum_{h=0,-1,2,-3}\mathbf1_{j-i=h}.                     \tag{6}
 \end{aligned}
\]
The equal self-pairing patterns also follow by conjugating the arcs.

## 4. Rank of the pairing and the small case

All centers in (5) are perpendicular to \(V\), since the transvections fix the marked classes over the complex base. Compute the rank of (6) by regarding the two rows of translates as two copies of \(\mathbb F_2[T,T^{-1}]/(T^d-1)\). The circular block matrix has diagonal entry \(a\) and off-diagonal entries \(b,b(T^{-1})\) with
\[
 a=T^{-3}(1+T+T^2)(1+T)^4,\qquad
 b=T^{-3}(1+T+T^2)(1+T)^3 .
\]
The determinant is \(T^{-6}(1+T+T^2)^3(1+T)^6\). Both Smith factors over the Laurent polynomial ring have order three at \(T=1\), by taking the gcd of the entries and the determinant. No other root of the determinant is a \(d\)-th root of unity. Thus the rank over \(\mathbb F_2\) is
\[
                       2d-2\min(3,2^{v_2(d)}).
\]
This proves (4), including nondegeneracy of \(V\) when \(d\equiv2\bmod4\), and shows that the images of (5) span \(\mathcal H\).

For \(d=5\), \(A_0,\ldots,A_3,B_0,\ldots,B_3\) form a basis. Indeed the two sums of five vectors vanish by (5), and we have just proved rank eight. On this basis (6) has same-letter differences \(\pm1\) and cross-differences \(0,-1\). The monodromy is generated by the rotation \(S_0\) and the transvections centered at \(A_0,B_j\) for some \(j\). The loop at zero has cycle counts given by the inverse of a product of these three loops. We may cyclically permute or invert the entire product, and interchange the two transvections after shifting a center by conjugation with \(S_0\). Thus the five offsets \(j\) suffice.

The [direct permutation count](Dec26RSBinomialChecks.py) gives two orbits of nonzero classes, of sizes \(120,135\). The genera are \(12,17\) for four choices of offset and \(6,13\) for the other choice. Only one offset need be geometrically realized. In particular all the genera exceed one. Here and below the genus of an orbit of size \(N_0\) with the four permutation cycle counts \(c_i\) is given by
\[
                         2g-2=2N_0-\sum_i c_i                        \tag{7}
\]
by Riemann–Hurwitz on the compactified cover.

## 5. Large orbits for every \(d\ge7\)

We show that each orbit of a nonzero vector of \(\mathcal H\) has size at least
\[
                         M=2^{n_*-1}-2^{n_*/2-1}-1.                 \tag{8}
\]
In fact the monodromy contains all transvections centered on vectors of value one for some nonsingular quadratic form with the given polarization.

Start with \(A_0,A_1,A_2,A_3,B_0,B_3\). They span a nondegenerate six-dimensional space by (6). The Gram rows in binary, first entry least significant, are \(30,61,11,55,43,26\). Give the six generators quadratic value one. Starting with these vectors, repeatedly adjoin \(x+y\) if \(x,y\) are present and \(\langle x,y\rangle=1\). This reaches all 36 vectors of value one by a [six-bit check](Dec26RSBinomialChecks.py). The transvection with this new center is obtained by conjugation.

Here is a proof that the property extends to the whole space. Suppose it holds on a nondegenerate subspace \(U\) of dimension at least six, with quadratic form \(q\). The available transvections on \(U\) act transitively on nonzero vectors of each quadratic value. For two such vectors \(a,b\) of equal value with \(\langle a,b\rangle=1\), the center \(a+b\) suffices. When \(a,b\) are distinct and orthogonal, find a vector of the same value pairing to one with both. Such vectors of either value exist, since the affine space given by the two pairing conditions has direction \(\langle a,b\rangle^\perp\) on which the polarization is nonzero.

If \(U\) is proper, the spanning set (5) is connected under nonzero pairings by (6). Since \(U\) contains the seed, there is a center \(v+x\) with \(0\ne v\in U^\perp,\ 0\ne x\in U\). By spanning there is also a center \(w+y\) with \(w\in U^\perp,\ y\in U,\ \langle v,w\rangle=1\). Extend \(q\) to \(U\perp\langle v,w\rangle\) by
\[
                    q(v)=1+q(x),\qquad q(w)=1+q(y).
\]
Write \(\alpha=q(x),\ \beta=q(y)\). We have centers \(v+x'\) for all nonzero \(x'\) of value \(\alpha\), and similarly \(w+y'\) for value \(\beta\) when \(y\ne0\).

For any \(z\in U\) with \(q(z)=\alpha+\beta\), write \(z=x'+y'\) with \(x',y'\ne0\), of values \(\alpha,\beta\) and mutually orthogonal. Indeed choose \(x'\) of value \(\alpha\) in \(z^\perp\), avoiding \(0,z\). This is possible because \(z^\perp\) contains a nondegenerate four-dimensional space, with more than two vectors of either value. The two centers then pair to one, giving \(v+w+z\). If the initial \(y=0\), first pair \(w\) with \(v+x'\) to give \(v+w+x'\) for all the nonzero choices. Using these and the \(v+x'\) by the same decomposition gives \(w+y'\) for every value-zero \(y'\), restoring the preceding argument. Finally mixing the \(v+w\) coset with each of the other two cosets by the decomposition gives all their missing centers, including a center with zero \(U\)-part when needed. This proves the property on the enlarged subspace. Induction finishes the proof.

The two quadratic values have counts \(2^{n_*-1}\pm 2^{n_*/2-1}\), since the signed sum factors over a symplectic basis into \(n_*/2\) sums of absolute value two. Transitivity just proved gives (8), allowing for removal of zero.

## 6. Cycle counts at zero and infinity

For a positive integer \(k\) prime to three put
\[
  b(k,j)=2\left(\gcd(k,j)-1+\mathbf1_{k/\gcd(k,j)\ {\rm even}}\right).
\]
On a cyclic cover \(z^k f(a)=1\) as in (3), the \(j\)-th power of the deck shift has fixed dimension \(b(k,j)\) on first homology modulo two. In fact the cover of a disk containing the three finite branch points retracts to the lift of a tree joining them. This graph has three vertices, with two families of \(k\) parallel edges joining consecutive vertices. One can take a regular neighborhood of that tree, lifting the small vertex disks as disks and the strips between them as \(k\) strips each. Capping the single boundary component above infinity leaves the same first homology. The two families give two copies of the sum-zero subspace of the \(k\)-cycle. A fixed vector on one copy is constant on each of \(\gcd(k,j)\) cycles, with the sum condition automatic exactly for even cycle length.

This bounds the fixed dimension on \(\mathcal H\) at infinity by \(b(d,j)\), since passing to an invariant subquotient cannot increase the dimension of the kernel of \(S_0^j-1\). For the action \(R_0\) at zero we claim the bound
\[
         \dim\ker(R_0^j-1\mid\mathcal H)
           \ \le\ n_*-2e + b(e,j)+2\mathbf1_{3\mid j}.                \tag{9}
\]

We detail the degeneration giving (9). In the projective plane the central fiber of (1) consists of a line \(u=0\) of multiplicity \(e\) and three simple lines concurrent at \(X=0,u=-1\) in the affine part. These meet \(u=0\) transversely in three distinct points. Near \(L=0\) the normalized smooth fiber is obtained from two surfaces with three boundary circles each by joining corresponding circles by three cylinders.

* Over the line of multiplicity \(e\), remove small disks about its three intersection points. Off these disks the covering is the cyclic cover given, after rescaling \(u\) by \(L^{1/e}\), by \(z^e F(X,1)=1\) at \(L=0\). More explicitly the rescaled equation is \(z^e F(X,1+L^{1/e}z)=1\), a smooth deformation over the bounded part with the disks deleted. At infinity the local model \(u_{\rm loc}^e=L W^d\) caps the cover with one disk. The monodromy after capping the three remaining ends is the deck shift or its inverse.
* At the triple point absorb the unit \(u^e\) by scaling the two local coordinates \(X,1+u\) by the same local cube root. The remaining equation is the homogeneous cubic \(F=L\), whose local fiber is the cubic \(F=1\) with three ends. This follows also by scaling a small ball by \(L^{-1/3}\) and using the three transverse points at infinity of \(F=1\). On capping the ends, the action is common multiplication by a cube root of unity. This is the shift of the degree-three cyclic cover of the line of directions, branched at the three simple roots of \(F\). The capped curve has genus one and no nonzero fixed two-torsion under this order-three action, by norm and pullback to the genus-zero quotient.
* Each simple line outside the triple point and its intersection with \(u=0\) gives a cylinder, after including the regular point at infinity. The transverse intersection has equation \(u_{\rm loc}^e z=L\) after absorbing a unit and adds one annulus. In particular all three connections are fixed individually by monodromy. These local descriptions exhaust the fiber by compactness.

For completeness the first homology has an invariant filtration. The three joining circles span dimension two, with the single relation given by their sum. The perpendicular space modulo that span is the direct sum of the homologies of the capped pieces. The remaining quotient is dual to the circle span. These descriptions follow by cutting along the three circles, or by taking cycles on the two capped pieces, two circles and two independent cycles going out along one cylinder and back along another. Thus two trivial pieces of dimension two each are added to the capped homologies. For odd \(d\) this proves (9), since \(n_*-2e=4\).

For even \(d\), \(e\) is odd. Neither capped action has eigenvalue one in characteristic two. On the first this follows from \(b(e,1)=0\), and on the second from its order-three calculation. Hence the generalized one-eigenspace in the full homology has dimension four and the complementary primary summands are precisely those of the two capped actions. Passing through \(V^\perp\) and its quotient removes only trivial constituents, since \(V\) and its dual have trivial geometric monodromy. This leaves generalized one-eigenspace of dimension \(n_*-2e\), proving (9).

## 7. Genus and arithmetic conclusion

Let \(\Omega\) be any nonzero orbit on \(\mathcal H\), of size \(N_0\ge M\). Define \(p(h)=\min(1,(2^h-1)/M)\). By averaging the number of fixed vectors over powers of an operator, (9) and the bound at infinity give
\[
 \frac{c_\infty}{N_0}\le \frac1d\sum_{j=0}^{d-1} p(b(d,j)),\qquad
 \frac{c_0}{N_0}\le \frac1{3e}\sum_{j=0}^{3e-1}
              p\big(n_*-2e+b(e,j)+2\mathbf1_{3\mid j}\big).
\]
One can average over a common multiple of the actual order and the period of the upper bound.

For either transvection the fixed fraction \(p_v\) is bounded by
\[
                       p_v\le\frac12+\frac{2^{n_*/2}}{2M}.             \tag{10}
\]
Indeed \(N_0(2p_v-1)=\sum_{x\in\Omega}(-1)^{\langle x,v\rangle}\) is constant on the orbit of \(v\), of size at least \(M\). Summing the squared expression over all \(v\) gives \(2^{n_*}N_0\) by orthogonality. Each transvection has \(N_0(1+p_v)/2\) cycles.

The two displayed cycle fractions plus the right side of (10) have sum less than one. For \(d=7,8,10,11\) their upper bounds sum respectively to
\[
       15599/16926,\quad 4303/4950,\quad 4816691/6854190,\quad
       23423383/34569150,
\]
as checked by the [script](Dec26RSBinomialChecks.py). For \(d\ge13\) use \(M\ge2^{n_*-2}\), \(n_*\ge 2d-6\). When \(d\nmid j\), \(b(d,j)\le d\), and when \(e\nmid j\), \(b(e,j)\le e\). The sum is therefore bounded by
\[
        \frac1d+2^{8-d}+\frac1e+2^{4-e}+\frac12+2^{1-n_*/2}<1 .
\]
Formula (7) gives genus greater than one for every such orbit.

The nonzero vectors form a finite étale cover of our open line over \(\mathbb Q\). Its connected components over \(\mathbb C\) correspond to precisely the monodromy orbits just bounded. Their smooth projective completions are defined over a number field after a finite extension. By [Faltings' theorem](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/12.Clay/paper.pdf#page=15) the cover has only finitely many rational points. Section 1 and the rationality argument in Section 2 then give finiteness of \(\mathcal E_e\), allowing the two omitted nonzero parameters.

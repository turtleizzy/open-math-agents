# The only possible integral linear projection at a 3-adic mark

Let \(v=v_3\), normalized by \(v(3)=1\). Let \(x_1,x_2,x_3\in\mathbb Q_3(t)\) be regular at zero with \(x_i(0)\in\mathbb Z_3\). Put
\[
     3f=\sum_i x_i^3,\qquad L=\sum_i a_i x_i,\qquad
     a_i\in\mathbb Z_3,\qquad \min_i v(a_i)=0 .
\]
Use subscripts on \(f,L\) for Taylor coefficients, so \(f_1=f'(0)\).

**Theorem.** Suppose \(f,L\in\mathbb Z_3[[t]]\) and \(f_0,f_1\) are units. Write \(\kappa\in\{1,-1\}\) for the residue of \(f_0\) modulo three. Then for some \(e\in\{1,-1\}\),
\[
 \boxed{\quad
  a_1\equiv a_2\equiv a_3\equiv e\pmod3,\qquad
  L_1\equiv e f_1\pmod3,\qquad L_0\equiv3e\kappa\pmod9 .
 \quad}                                                               \tag{1}
\]
In particular an integral Taylor expansion is impossible for any one coordinate, pair sum or difference. For the ordinary total it is impossible unless \(f_0\equiv\kappa\bmod9\), or equivalently the marked level is \(\pm3\bmod27\). The theorem allows arbitrary poles and degrees in the three coordinates.

Here are slightly stronger versions proved below.

* For (1) one can keep the conditions at indices zero and one and require only
\[
      v(g_i)+(i-1)/2>0\quad (i\ge2,\ g=f,L).                         \tag{2}
\]
For the conclusion on the three \(a_i\) alone the inequalities for \(L\) may be weak.
* When \(a_i\equiv e\bmod3\) for all \(i\), the derivative congruence alone holds for \(f_0\) a unit, \(f_1,L_1\in\mathbb Z_3\), with the weaker hypothesis
\[
            v(g_i)+i>1\quad (i\ge2,\ g=f,L).                         \tag{3}
\]
In particular the derivative of the total must vanish modulo three at a **fixed** level of valuation one if its expansion satisfies (3) and has integral first derivative.

For example, consider a section of \(\sum x_i(n)^3=n\) over \(\mathbb Q_3(n)\) with integral specialization at \(v(n_0)=1\). Take \(t=(n-n_0)/3\). The ordinary total \(S(n)\) cannot have a Taylor expansion at \(n_0\) over \(\mathbb Z_3\), since \(3S'(n_0)\) would be zero modulo three. More quantitatively, if \(S=\sum b_i(n-n_0)^i\), write \(m=\min(0,v(3b_1))\). Unless \(3b_1\equiv1\bmod3\), there must be some \(i\ge2\) with
\[
                           v(b_i)\le 1-2i+i m .
\]
Indeed apply (3) after replacing \(t\) by \(3^{-m}t\). At a constant level \(3f_0\), a total \(S(t)=s_0+s_1t+s_2t^2\) with \(s_1\ne0\) requires \(v(s_2)<2v(s_1)\), by normalizing the linear coefficient to one. In the quadratic case its value at the vertex is therefore divisible by three.

The Gauss arguments are on paper. [Lean](Dec29AGIAnalyticTotal.lean) checks algebraic identities, the exponent test and the shifted cusp exclusion. Compare the [polynomial degree bound](Dec29WildNine.md), which uses the integral critical weight, and the [global test on the coefficients of a polynomial total](Dec26RSOneSlope.md). No existence or nonexistence conclusion about isolated integer triples follows here.

## 1. Weights and a shifted cusp

For \(c>0\), write \(v_c\) for the Gauss valuation assigning \(t\) weight \(c\). On a polynomial this is \(\min_i(v(g_i)+ci)\), and on a quotient take the difference. At rational \(c\) use \(t=3^c T\) and extend the constants to allow all indicated fractional powers. For a rational function of valuation at least \(d\), its reduction at depth \(d\) means reduction of the function divided by \(3^d\), as a rational function of \(T\) over \(k=\overline{\mathbb F}_3\). It is zero for strict inequality. Take the fractional powers compatibly. At \(c=a/b\) in lowest terms the value group for the original rational functions is contained in \(\frac1b\mathbb Z\). A nonzero reduction at depth \(d\) has the form
\[
                        T^i \phi(T^b),\qquad ai\equiv bd\bmod b       \tag{4}
\]
by comparing exponents in numerator and denominator.

The valuations of nonzero functions are continuous piecewise affine, with integer slopes, and tend to the valuation of the value at zero for a regular function. If a valuation reaches a threshold from below as \(c\) increases, the reduction there has a pole at infinity when the left slope is positive. This slope is the difference of the largest active exponents in numerator and denominator. In particular, when several inequalities \(v_c(g_j)\ge d_j(c)\) first hold simultaneously, with nondecreasing affine thresholds of rational slopes and intercepts, at least one of the reductions at the thresholds has a pole at infinity. We use this at finite first crossings only. Identically zero functions impose no constraint.

Under (2), \(v_c(g-g_0-g_1t)\ge2c\) by the integral coefficient valuations for \(c\ge1/2\). The same bound follows from (3) for \(c\ge1\). These estimates hold first in the interior by convergence of the Taylor series, hence also at the endpoint by continuity of rational Gauss valuations. For the weak version of (2), \(v_c(L-L_0)\ge c\) for \(c\ge 1/2\).

We will use that a smooth projective plane cubic has no nonconstant rational parametrization, also in characteristic three, by Lüroth's theorem. There is a second, different obstruction at a cuspidal cubic.

**Shifted cusp lemma.** For \(\beta\in k^\times\) and \(3\nmid j\), the identity
\[
                 y^2=\beta+U^j h^3,\quad y,h\in k(U),\ h\ne0        \tag{5}
\]
is impossible. Indeed \(y\) is nonconstant, and has no zero at zero or infinity by orders modulo three. At any other zero \(h\) is finite and nonzero. Differentiating there gives zero on the left and a nonzero value on the right. For the polynomial version in Lean, invert \(U\) if necessary to make \(j>0\). Writing \(y=P/Q\) in lowest terms and clearing denominators gives
\[
        2UP(P'Q-PQ')=j(P^2-\beta Q^2)Q .
\]
Thus \(P\) divides \(Q^3\) and is constant, then degree comparison forces \(Q\) constant. The theorem **shiftedCusp** includes this differentiation from the equation with denominators cleared.

## 2. Unequal coefficients modulo three

Reduction of the level modulo nine gives \(x_i(0)\equiv\kappa\bmod3\) for all \(i\), since cubes modulo nine are \(0,\pm1\). Put
\[
 h_i=x_i-x_i(0),\quad W=h_1+h_2+h_3,\quad R=h_3,\quad D=h_1-h_2.
\]
Our identities are
\[
\begin{aligned}
 f-f_0 &=\sum_i x_i(0)^2 h_i+\sum_i x_i(0) h_i^2+\tfrac13\sum_i h_i^3,\\
 \sum_i h_i^2 &= 3R^2/2-RW+W^2/2+D^2/2,\\
 \tfrac13\sum_i h_i^3 &=R^3/4+W^3/12+(R^2W-RW^2)/4+(W-R)D^2/4.       \tag{6}
\end{aligned}
\]
At \(c=1/2\) it is impossible that all the \(h_i\) have valuation at least \(1/2\). Indeed at depth \(1/2\) the first equation gives
\[
                         \bar f_1 T=w+w^3
\]
with \(w\) the reduction of \(W\) at this depth. There is no such rational function, by poles or degree.

Suppose first \(a_1\equiv a_2\not\equiv a_3\bmod3\), after reordering. Starting at \(1/2\), take the first \(c\) with
\[
                 v_c W\ge1/2,\qquad v_c h_i\ge1/4\ \text{for all }i.
\]
It exists by vanishing at the mark, and is strictly greater than \(1/2\) by the value group at \(1/2\). Since \(v_c(L-L_0)\ge c\), we get \(v_c h_3\ge1/2\) and \(v_c(h_1+h_2)\ge1/2\). Write \(w,d\) for the reductions of \(W,D\) at depths \(1/2,1/4\). At least one is nonconstant by the crossing property. Equation (6) at depth \(1/2\) gives
\[
                          w+w^3+\kappa d^2/2=0 ,
\]
a smooth cubic, impossible. Here the errors from replacing \(x_i(0)^2,x_i(0)\) by \(1,\kappa\) have valuation greater than \(1/2\).

In the remaining unequal case, the \(a_i\) are pairwise distinct modulo three. Reorder and scale the projection by a unit to arrange the residues \((1,-1,0)\). Now take the first \(c\) with \(v_c W\ge1/2,\ v_c h_i\ge1/6\). Again \(c>1/2\). We have \(v_c D\ge1/2\). Write \(w,r\) for the reductions of \(W,R\) at \(1/2,1/6\). At least one is nonconstant. In (6) the sum of squares has valuation greater than \(1/2\), giving
\[
                              w+w^3+r^3=0.
\]
Both \(w,r\) are nonzero. For \(c=a/b\) we have \(6\mid b\), and by (4) we may write \(w=T^{b/2}\phi(T^b),\ r=T^i\psi(T^b)\) with \(i=b/6\) or \(5b/6\). In the variable \(U=T^{b/2}\),
\[
          (1/w)^2=-1-U^{6i/b-3}\big(\psi(U^2)/\phi(U^2)\big)^3
\]
contradicts (5), since \(6i/b-3=\pm2\). This proves the row congruence.

## 3. Weights for a row congruent to the total

Multiply the row and \(L\) by \(e\) so that \(a_i\equiv1\bmod3\). Take \(s_i\in1+3\mathbb Z_3\) with \(s_i^2=a_i\) by Hensel lifting, and put
\[
 b=(s_1^3+s_2^3+s_3^3)/3,\quad m_i=s_i^3/b,\quad u_i=x_i/s_i,\quad
                         F=f/b,\quad \ell=L/b .
\]
Then \(b\equiv1\bmod3,\ m_i\equiv1\bmod3,\ m_i-m_j\equiv0\bmod9\), and
\[
             \sum m_i=3,\qquad \sum m_i u_i^3=3F,\qquad
             \sum m_i u_i=\ell .
\]
Write \(u_i(0)=\kappa+3p_i,\ q=\ell_0/3=\kappa+\sum m_i p_i,\ \tau=\ell-\ell_0\). Thus
\[
 F_0\equiv\kappa+3\sum m_i p_i\bmod9,\qquad
 q\equiv\kappa\bmod3\ \Longleftrightarrow\ F_0\equiv\kappa\bmod9.   \tag{7}
\]
In this section use \(h_i=u_i-u_i(0)\) and keep the definitions of \(W,R,D\) from (6). We have
\[
\begin{aligned}
 F-F_0-\tau &=
 \sum_i m_i\big((u_i(0)^2-1) h_i+u_i(0)h_i^2+h_i^3/3\big),\\
                   \sum_i m_i h_i&=\tau.                            \tag{8}
\end{aligned}
\]
For \(v_c R\ge p,\ v_cD\ge3p/2,\ v_c\tau\ge c\ge p>0\), all \(v_c h_i\ge p\) since \(m_1+m_2\) is a unit. Then \(v_c(W-\tau/m_1)\ge 2+p\).

Here are the estimates at such a crossing, with \(r,d\) the reductions of \(R,D\) at \(p,3p/2\). In the cases used below \(c\ge 2p,\ 0<p\le1/2\). Up to terms of valuation **strictly greater** than \(3p\), the right side of (8) is
\[
  3\alpha_0 R+\kappa(D^2/2-RW)+R^3/4+W^3/12,\qquad
             \alpha_0=\tfrac13\sum_i m_i (u_i(0)^2-1).              \tag{9}
\]
Indeed \(h_1,h_2\) differ from \(-R/2\) by terms of valuation \(>p\), and \(-R/2-R\) has valuation \(\ge1+p\). Replacing the quadratic coefficients by \(\kappa\) costs at least \(1+2p>3p\). Replacing the \(m_i\) in the cubic terms by \(m_1\) costs at least \(1+3p\). To replace that common weight by one, each term of the last line of (6) has valuation \(>3p-1\) since \(v_c W\ge2p\). The other omitted terms in (6) all have valuation \(>3p\). Finally
\[
                 \alpha_0\equiv2\kappa(q-\kappa)\pmod3 .            \tag{10}
\]

### The face above weight one

Suppose \(F_1-\ell_1\) is a unit. Use (3) for this case. At \(c=1\) the bounds \(v_cR\ge1/2,\ v_cD\ge3/4\) are impossible, since (9) has valuation at least \(3/2\) but the left side of (8) has valuation one. At the first simultaneous crossing of these bounds, \(c>1\). Thus \(v_c W>1\), and the term \(W^3/12\) has valuation greater than two. If \(c<3/2\) the left side still has strictly lower valuation than (9). At \(c=3/2\) we have \(d=0\) by the value group, so
\[
                 r^3+\bar\alpha_0 r=(\bar F_1-\bar\ell_1)T
\]
is impossible by degree. If \(c>3/2\) the reduction gives
\[
                         r^3+\bar\alpha_0 r+\kappa d^2/2=0.         \tag{11}
\]
For \(q\not\equiv\kappa\bmod3\) this is a smooth cubic, impossible because one reduced function is nonconstant. The case of zero \(\bar\alpha_0\) under a derivative mismatch is treated in Sections 4 and 5.

### The face below weight one

Now assume \(F_1\equiv\ell_1\not\equiv0\bmod3\), and use (2). We will show \(q\equiv\kappa\bmod3\). If the preceding bounds on \(R,D\) fail at \(c=1\), take the same first crossing above one. The left side of (8) now has valuation at least \(\min(c+1,2c)>2\), so (11) holds, proving the assertion.

Otherwise, on \(1/2\le c\le1\) take the first simultaneous crossing with \(p=c/2\). At \(c=1/2\) both bounds would force every \(h_i\) to have valuation at least \(1/2\), and multiplying by \(s_i\) gives the impossibility in Section 2. The crossing is strictly below one as well, since at one both inequalities would be strict by integer valuations. Now \(v_cW=c\) with reduction \(\bar\ell_1 T\), and the left side of (8) has valuation at least \(\min(c+1,2c)>3p\). In (9) the linear term has valuation \(>3p\), and \(W^3/12\) has valuation \(3c-1\).

* If \(c<2/3\), this last term is the only one of valuation below \(3p\).
* At \(c=2/3\), \(d=0\) by the value group. We would have \(r^3-\kappa\bar\ell_1 T r+\bar\ell_1^3 T^3=0\). A rational root must be a polynomial of degree one, impossible by the coefficient of \(T^2\).
* If \(2/3<c<1\) we get \(r^3-\kappa\bar\ell_1 Tr+\kappa d^2/2=0\). Substitute \(T=U^4\) and use \(r(U^4)/U^2,\ d(U^4)/U^3\). They lie on a constant smooth cubic and so are constant. Both must then vanish by orders at zero, contradicting the crossing.

This proves the remaining assertion under matched derivatives.

## 4. The derivative mismatch at a singular reduction

Assume now
\[
              q\equiv\kappa\bmod3,\qquad \lambda=F_1-q^2\ell_1
                    \ \text{is a unit}.
\]
Use only (3). Move the center to \(q\) in all three coordinates, so \(h_i=u_i-q\) and \(\sum m_i h_i=\tau\), with \(W,R,D\) taken from these new \(h_i\). Set
\[
 \Delta=F_0-q^3,\qquad
 J=F-q^3-q^2\tau
       = q\sum m_i h_i^2+\tfrac13\sum m_i h_i^3.                    \tag{12}
\]
At the mark \(h_i(0)=3z_i\) with \(z_i\) integral and \(\sum m_i z_i=0\). Thus
\[
       \Delta=9q\sum m_i z_i^2+9\sum m_i z_i^3 .
\]
In particular \(v(\Delta)\ge2\), and if \(v(\Delta)\ge3\), all three \(z_i\) have the same residue. Indeed \(\sum m_i z_i^3\equiv0\bmod3\), and the only triple of sum and sum of squares zero over \(\mathbb F_3\) is a triple of equal entries. We always have \(v(R(0))\ge1,\ v(D(0))\ge1\), with \(v(D(0))\ge2\) when \(v(\Delta)\ge3\).

When \(v_cR\ge p,\ v_cD\ge3p/2,\ c\ge3p\) for \(p=2/3\) or \(1\), the right side of (12), up to terms of valuation \(>3p\), is
\[
                   3q R^2/2+qD^2/2+R^3/4 .                        \tag{13}
\]
Indeed \(v_cW\ge\min(c,2+p)\ge3p\), and (6) applies. For the quadratic terms one first replaces each \(m_i\) by \(m_1\), at cost \(2+2p>3p\), then uses (6) to see that replacing the common weight by one costs more than \(3p\). The left side near the mark is \(\Delta+\lambda t\) up to valuation \(\ge2c\) for \(c\ge1\).

### When \(v(\Delta)=2\)

At \(c=2\), the bounds for \(p=2/3\) cannot hold. Otherwise, by integer valuations \(v_cR\ge1\), so \(qD^2/2\) would give a square proportional to a linear polynomial at depth two. Take the first simultaneous crossing of these bounds above two, which exists by the marked values and eventual constancy or increase of each valuation. At depth two, with \(r,d\) the reductions at \(2/3,1\), we have
\[
                       r^3+\kappa d^2/2=\overline{\Delta/9}.
\]
Here \(r\ne0\), since one reduced function is nonconstant. Write \(c=a/b\) in lowest terms. Then \(3\mid b\), and (4) gives \(r=T^i\phi(T^b),\ d=\psi(T^b)\) with \(i=b/3\) or \(2b/3\). In variable \(U=T^b\) this is (5), a contradiction.

### When \(v(\Delta)\ge3\), including \(\Delta=0\)

Use \(p=1\). At \(c=3\), the bounds would force \(v_c D\ge2\). At depth three the right side of (13) would give a cubic in \(r\) equal to a nonconstant linear polynomial in \(T\), impossible. Take the first crossing above three. Now the reductions \(r,d\) at \(1,3/2\) satisfy
\[
               r^3+\kappa(r^2+d^2)/2=\overline{\Delta/27}.          \tag{14}
\]
At least one has a pole at infinity. If the right side is nonzero the cubic is smooth and we have a contradiction. For zero right side the nodal cubic has rational parametrization
\[
                h=d/r,\qquad r=-(1+h^2)/(2\kappa),\qquad d=hr .
\]
The function \(h\) must have a pole at infinity. In particular the two values \(h=\pm\sqrt{-1}\) give **two distinct finite** residue classes mapping to the node \(r=d=0\). We finish by showing each of these classes must contain a zero of one and the same analytic function which has at most one zero in the entire disc.

## 5. The two branches of the node

Work on the disc \(v(t)\ge c>3\) just obtained, allowing algebraic points and extensions of constants. Write \(P=R/3,\ Q=D/(3\sqrt3)\). Regard (12), with the right side minus the left divided by 27, as a polynomial \(G(P,Q,t)\) by solving
\[
 h_3=3P,\qquad h_1-h_2=3\sqrt3 Q,\qquad \sum m_i h_i=\tau .
\]
The coefficients are integral analytic on the disc and the reduction is the left side of (14). This follows from the calculation (13) applied with \(P,Q\) as indeterminates of weight zero. These properties persist on every subdisc. There is a critical point in the variables \(P,Q\) at
\[
                P_*=\tau/9,\qquad Q_*=0,
\]
since there all \(h_i=\tau/3\) and the derivatives of the right side of (12) in the \(h_i\) are proportional to the \(m_i\). Its critical value is
\[
                 g(t)=\frac{(q+\tau/3)^3-F}{27}.                  \tag{15}
\]
It has at most one zero in the disc. Indeed its numerator is \(-\Delta-\lambda t\) plus terms of degree at least two of Gauss valuation strictly greater than \(c\), by (3) and \(c>3\). For distinct arguments in the disc the difference quotient of those terms has positive valuation, so the full difference quotient is a unit.

We give the details connecting a residue node to a zero of (15), to allow arbitrary cancellations in the reductions of \(P,Q\). Every disc below has a Gauss variable \(T'\), obtained by translation and scaling. A finite residue class is the open subdisc where \(T'\) reduces to the specified residue. The following two observations will be used.

1. If the reductions of \(P,Q\) are rational functions regular and zero at a finite residue class, their Gauss valuations become strictly positive on slightly shrinking into that class. This follows by factoring numerator and denominator, with slope equal to the order of the reduced function there. A function already of positive Gauss valuation stays positive on slight shrinking.
2. On a disc where \(P,Q\) are Gauss integral with a nonconstant reduction satisfying (14) with right side zero, there is a finite residue class mapping to the node. In fact at most one of the two preimages in the parametrization can be confined to infinity. When infinity maps to the node or to infinity, there is also a finite residue class **away from the node** where \(P-1\) has a zero in reduction. Indeed \(r=1\) requires \(h^2=-1-2\kappa\). If this has two distinct roots, at least one is attained at a finite value of \(T'\). If there is only one root, it is zero. In the argument below infinity always maps either to the node or to infinity, so in that case the preimage is finite as well. A zero in reduction lifts to at least one actual zero of \(P-1\) in the class by factoring that rational function over algebraic constants. This also works for multiple zeros in reduction.

Consider a finite residue class mapping to the node, and suppose it contains no zero of \(g\). We claim there is an algebraic point of this class where \(P,Q\) do not both have strictly positive valuation, counting a pole as failure. Suppose to the contrary that both have positive valuation throughout. They are analytic on the open disc and have strictly positive Gauss valuations on every strictly smaller closed disc in it. This follows from rationality and infinitude of the algebraic residue field, by evaluating at a generic residue. Set \(u=P-P_*, v'=Q\). Taylor expansion at the critical point gives
\[
                  -g= A u^2+Buv'+C v'^2 ,
\]
where \(A,C\) reduce to \(\kappa/2,\ B\) to zero on every such closed disc. Indeed the polynomial \(G\) specializes at the critical point modulo the maximal ideal to the nodal cubic at its node. We can take an analytic square root \(s\) of \(B^2-4AC\) throughout the open disc, by choosing a square root of its nonzero constant residue and lifting by the binomial series or Newton iteration on each smaller disc. Then
\[
       -4Ag=(2Au+(B+s)v')(2Au+(B-s)v').                           \tag{16}
\]
On concentric closed discs exhausting the open class the Gauss valuation of \(g\) is constant, since it is rational and has neither zeros nor poles there. This follows by factoring. The two factors on the right have positive Gauss valuations which are nonincreasing as the discs expand, since both are analytic. Their sum as valuations is constant by (16) and multiplicativity of Gauss norms, so each is bounded below by a fixed positive number. The linear system in \(u,v'\) has unit determinant. Hence \(P,Q\) also have Gauss valuations bounded below by a fixed positive number, using \(v_c P_*>0\) on the original disc. This contradicts continuity of the rational Gauss valuations on approaching the parent disc, where at least one reduction is nonzero. The claim follows.

Shrink toward such a point, starting just inside the residue class, until one of \(P,Q\) first reaches Gauss valuation zero. This happens at finite rational weight by piecewise affinity and the choice of the point. The corresponding reduction is nonconstant and vanishes at infinity since the left slope is negative. The other coordinate has either zero reduction or the same strict decrease into valuation zero, so it too vanishes at infinity. Thus we have a smaller closed disc with nonconstant reduction, with infinity mapping to the node. It still contains no zero of \(g\).

By observation 2 choose a finite residue class mapping to the node inside this smaller disc, and repeat. Each step supplies a distinct zero of \(P-1\) in the current disc **outside** the next chosen class. Infinitely many such zeros are impossible for the nonconstant rational function \(P\). Therefore every original finite residue class mapping to the node contains a zero of \(g\). The two classes from (14) contradict the uniqueness in (15). This proves the derivative congruence in the remaining case, and completes the theorem.

## 6. Application to all two-term Laurent totals

Consider a section with level \(n\), ordinary total \(A n^i+B n^j\) over \(\mathbb Q_3(n)\), for any distinct **integer** exponents \(i,j\). Suppose it gives integral coordinates at \(v(n_0)=1\). Put \(u=A n_0^i,\ w=B n_0^j,\ D=j-i\), and let \(\kappa\equiv n_0/3\bmod3\) as before. Then
\[
   n_0\equiv 3\kappa\bmod27,\qquad
   u+w\equiv3\kappa\bmod9,\qquad
   D w\equiv\kappa\bmod3,\qquad v(u)=v(w)=-v(D).                   \tag{17}
\]
In particular both terms are necessary. For \(i=1,j=2\) we obtain \(v(A)=-1,\ v(B)=-2,\ Bn_0/A\equiv5\bmod9\). Over \(\mathbb Q\) only the row \(v_3(B^2/A^5)=1\) of [the rank-one bound](Dec29AGIQuadraticTotal.md) can then contribute such a specialization.

To prove (17) write \(n=n_0(1+t)\) and multiply all three coordinates by \((1+t)^{-i}\). Now
\[
                f=(n_0/3)(1+t)^{1-3i},\qquad L=u+w(1+t)^D.
\]
Here \(f\) is integral with \(f_1\equiv\kappa\bmod3\), and \(v(L_k)\ge v(Dw)-v(k)\) for \(k\ge1\) by \(k\binom{D}{k}=D\binom{D-1}{k-1}\). If \(m=v(Dw)<0\), replace \(t\) by \(3^{-m}t\). The resulting \(L\) has integral coefficients with unit derivative, since \(-(k-1)m\ge v(k)\). The level has nonunit derivative after division by three. This contradicts the derivative assertion under (3). Thus \(m\ge0\) and (3) applies directly, giving \(Dw\equiv\kappa\bmod3\). This forces \(m=0,\ v(u)=v(w)=-v(D)\), since \(u+w\) is divisible by three.

For the remaining conclusion, (2) holds except possibly for \(L_3\). This coefficient can have valuation \(-1\) when \(3\mid D\). In that case
\[
                3 L_3=Dw(D-1)(D-2)/2\equiv L_1\bmod3 .
\]
We spell out the small change in Section 3. For \(c>1/2\), \(v_c\tau=c\) with the same linear reduction as there, and at \(1/2\) we still have \(v_c\tau\ge c\). Above weight one the estimates are unchanged. At the crossing below one, move \(L_3t^3\) to the right of (8), leaving the same valuation bound on the left by (2) for the other coefficients. At weight \(3c-1\) its contribution **adds** to that of \(W^3/12\), giving the nonzero coefficient \(3L_3+L_1^3/4\equiv2L_1\bmod3\) on \(T^3\). For \(c<2/3\) this is again the unique lowest weight, and at \(c=2/3\) the same linear-root contradiction applies with this nonzero coefficient. For \(c>2/3\) the term is above the weight used. Thus we still have \(q\equiv\kappa\bmod3\), which by (7) proves (17).

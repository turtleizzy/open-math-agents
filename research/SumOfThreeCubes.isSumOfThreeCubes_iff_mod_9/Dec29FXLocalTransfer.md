# Local transfer of the cubic oscillatory integral

Retain the notation of [Pencil](Dec29FXPencil.md), including the
right-eigenline matrix \(B_v\), the cyclic permutation \(\rho\), and
\(L_j(U),N_d(U)\) from the conic. Write
\[
       f_0(Z)=Z^3-sZ^2+eZ,\qquad C=s^2-3e.
\]
In both the real and finite calculations the right-eigenline map
replaces a three-dimensional oscillatory integral by a one-dimensional
integral over an elliptic curve. The following are exact identities.
They concern the **complete** \(x\)-integral and do not remove the
small-representative requirement at a fixed integer level.

## Prime powers away from the exceptional directions

Let \(p>3\) be prime, \(k\ge2,\ q=p^k,\ R_k=\mathbb Z/q\),
and \(\psi_k\) a primitive additive character. Take \(U\in R_k^3\)
with \(C\not\equiv0\bmod p\). Write \(\mathcal E_k\) for cyclic
classes of points of \(E\) over the unramified cubic extension ring
modulo \(p^k\) such that
\[
    l\bmod p\ne0,\qquad \sigma\xi=\rho^j\xi\quad
             \text{projectively for some }j\in\{0,1,2\},
\]
where \(\sigma\) lifts Frobenius. Thus at \(k=1\) these are exactly
the regular rational classes of [Pencil](Dec29FXPencil.md). The
values \(N_{d(\xi)}(U)\) descend to \(R_k\). Then
\[
 \boxed{\quad
 S_k(U)=\sum_{x\in R_k^3}\psi_k(D(x,U))
       =q\sum_{[\xi]\in\mathcal E_k}
              \psi_k(N_{d(\xi)}(U)).
       \quad}                                                       \tag{1}
\]
There is no assumption on the degree of a particular characteristic
root in the residue field. In fact (1) holds separately if one
restricts both arguments of \(\psi_k\) to any one residue \(n_0\bmod p\).

A useful detail about local coordinates is that each class modulo \(p\)
has exactly \(p^{k-1}\) lifts with one parameter in its residue disk.
For \(j=0\) this is ordinary smooth lifting. For \(j=1,2\), choose
a basis \(c_1,c_2,c_3\) of the unramified integer ring over \(\mathbb Z_p\).
Use the three columns \((c_i,\sigma^a c_i,\sigma^{2a}c_i)\),
where \(aj\equiv1\bmod3\). This basis change is invertible by
separability modulo \(p\), and puts the twisted projective condition
into ordinary descent of coordinates. A projective point fixed by
\(\sigma\) is rational by normalizing a unit coordinate. The equation
of the curve in this basis has rational coefficients by cyclic
symmetry and remains smooth. The class has three distinct residue
representatives, so one may work at any chosen one. The same argument
works with the line \(P\) in place of \(E\).

### A simple root in the residue field

Suppose first that \(f_0(Z)-n_0\) has a simple rational root
\(\lambda_0\). Every matrix with \(D\equiv n_0\bmod p\) has a unique
lift \(\lambda\) of this root for its own determinant and a unique
free eigenline lifting the specified one. This follows by simple
root lifting and a unit \(2\times2\) minor. Conversely one obtains
exactly these matrices by letting \(\lambda\) vary in its residue
disk and solving the incidence equations on the affine chart. Where
\(\det B_v\) is a unit the character sum vanishes, since \(f_0\)
maps the disk of \(\lambda_0\) bijectively onto that of \(n_0\).

At a center modulo \(p\) use the elimination in the proof of (2)
of [Pencil](Dec29FXPencil.md), now with \(\lambda\) variable and
\(w=1\). In regular coordinates \(y,z\) on the plane, with \(z=0\)
the kernel cubic \(E_v\), the equation is
\[
                     z x'+g(y,z,\lambda)=0 .
\]
The function \(g\) is affine linear in \(\lambda\). The coefficient
is a unit since \(l\) is nonzero at each such center when \(C\) is a
unit. On \(z=0\), the solution is
\(\lambda(y)=L_0(U)\) for the associated point of \(E\). Consequently
in the whole residue chart the equation is equivalent to
\[
                        \lambda=\lambda(y)+z b,                     \tag{2}
\]
with \(b\) an invertible affine change of \(x'\). Indeed after solving
for \(\lambda\) the constant term differs from its value at \(z=0\)
by a multiple of \(z\), and the coefficient of \(z x'\) is a unit.
All coordinates here work over every quotient by \(p^k\). One can
take \(z=\det B_v\) times a unit, using simple root lifting for the
inverse chart.

For fixed \(y\) and \(z\equiv0\bmod p\), let \(c=\lambda(y)\). Then
\[
 f_0(c+zb)=f_0(c)+z\big(f_0'(c)b+z(3c-s)b^2+z^2 b^3\big).
\]
The expression in parentheses permutes \(R_k\), since its difference
at \(b,b'\) is \(b-b'\) times a unit. The sum over \(b\) is zero
except at \(z=0\), where it is \(q\psi_k(f_0(c))\).
[Dec29FXHyperbolic.lean](Dec29FXHyperbolic.lean) checks this step
over a finite commutative ring, for any set of nilpotent transverse
coordinates containing zero. Now \(f_0(c)=N_d(U)\) by the first
two symmetric functions. Every class contributing to the right
side for this \(n_0\) has exactly one representative with
\(L_0\equiv\lambda_0\bmod p\), necessarily rational, by simplicity.
This proves (1) in this case, including a possible double root
different from \(\lambda_0\).

### Irreducible residue polynomial

The only remaining case is irreducibility, since a triple root
would force \(C=0\). We give the descent at stationary points to
justify using the same coefficient \(q\) when no eigenline is
rational over the residue field.

For a polynomial or integral analytic function on a residue disk,
the sum modulo \(p^k,\ k\ge2\), vanishes if some first derivative
is a unit. Translate one variable by multiples of \(p^{k-1}\).
On the left of (1) the surviving disks are therefore at singular
points of \(D=n_0\). Over the unramified cubic extension use any
root \(\lambda_0\) and (2). Because \(f_0'(c)\) is a unit this gives
the local normal form
\[
                      D=N_{d(y)}(U)+z b' ,                          \tag{3}
\]
where \(b'\) is the permutation in the previous paragraph.
The line map \(d\mapsto L_0(U)\) is unramified at the two relevant
directions by the nonzero discriminant in (5) of
[Pencil](Dec29FXPencil.md). Thus critical points of \(N_{d(y)}(U)\)
on \(E\) occur exactly at the double points of the two degree-three
fibers (1) there, meaning double roots in a fiber of a smooth curve.
They have ramification index two, so the second derivative is a unit.
The corresponding singular disk in (3) is \(z=b'=0\bmod p\).

These disks match over the ground field. There is at most one
double root in each of the two fibers. The two directions and all
their double roots are defined over the cubic residue extension,
since the characteristic polynomial splits there. The resulting
at most two nodes of the surface are fixed by Frobenius, as its
cube fixes them. On the curve side both regular direction classes
are rational by the irreducible-case argument in
[Pencil](Dec29FXPencil.md). The unique double root, when present,
gives a rational cyclic class as well. Pair each of these classes
with the node in its chart for the chosen \(\lambda_0\).
This accounts for every possible stationary contribution on both sides.

For the corresponding rational disks, the unique lifted critical
points have equal values by (3) and simple lifting of the gradient.
The quadratic forms given by half the Hessians are nonsingular.
Over the unramified extension the ternary one is isometric to the
unary one plus \(zb'\), by (3). Modulo \(p\) their determinants
therefore have ratio minus a square already over \(\mathbb F_p\),
since the residue extension has odd degree. The quadratic Gauss
sum in three variables is \(p\) times the one in a single variable.
This follows by diagonalizing and using \(G_2^2=(-1/p)p\) for the
ordinary quadratic Gauss sum, or by classification of nonsingular
quadratic forms over finite fields and summation on \(zb'\).

To see directly that the same comparison gives \(p^k\) for the
whole pair of disks, translate the lifted critical point to zero,
remove its constant and put \(x=pX\). In dimension \(m\) this gives
\(p^m\) times the sum at exponent \(k-2\) of a function congruent
to the same nonsingular quadratic form modulo \(p\), with the same
critical point. At exponent zero take the sum to be one. Each
further step at exponent at least two again localizes to zero,
so the last step is either one or the quadratic Gauss sum. The
dimension difference is two, giving exactly \(p^k\). This finishes
the proof of (1).

## All translations at inert primes

Suppose \(p\equiv2\bmod3,\ p>3\). Let \(\mathcal P^*_k\) be the
analogous classes of \(d\) on \(P\) with nontrivial Frobenius
rotation. Define
\[
 B_k(U)=p^k\left(
    \sum_{\mathcal E_k}\psi_k(N_d(U))
      -\frac32\sum_{\mathcal P^*_k}\psi_k(N_d(U))\right).
\]
For \(k=3j+r,\ 1\le r\le3\), write \(U=t{\bf1}+U'\) with
\(\sum U'_i=0\). Put \(g=t^3+t\sum_{i<j}U'_iU'_j\). Then
\[
 S_k(U)=B_k(U)+
 {\bf1}_{r\ge2,\ U'\equiv0\bmod p^{j+1}}\,
      p^{6j+3r-3}\psi_k(g).                                        \tag{4}
\]
For \(k=1\) this follows from (2) of [Pencil](Dec29FXPencil.md)
since the Fermat trace and \(\iota\) vanish. If \(U'\) is primitive
then \(C\) is a unit since the centered plane is anisotropic.
For \(k\ge2\) the second sum in \(B_k\) vanishes in this case.
Indeed nonsplit directions cannot give a simple rational
characteristic root modulo \(p\), and in the irreducible case
\(N_d\) is unramified on the line at every such point as above.

For \(U'=pW\) and \(k\ge2\), only \(x\equiv0\bmod p\) survives
since \(D(x,U)-g\equiv F(x)\bmod p\). We have
\[
 D(pX,U)=g+p^3D(X,W),\qquad N_d(U)=g+p^3N_d(W).
\]
At \(k=2,3\) the contribution is \(p^{3k-3}\psi_k(g)\) and
\(B_k=0\) since \(\#\mathcal E_1=p+1\) and
\(\#\mathcal P^*_1=2(p+1)/3\), with the same lift factor on both.
At \(k>3\) both \(S_k\) and \(B_k\) reduce by the factor
\(p^6\psi_k(g)\) to the corresponding sum at exponent \(k-3\)
and \(W\), with character \(a\mapsto\psi_k(p^3a)\).
This proves (4) by induction.

## The real transform

For real \(U\) and \(a\ne0\), set \(\mathrm e(y)=\exp(2\pi i y)\).
All directions on \(E(\mathbb R)\) have \(l\ne0\). There is a
positive invariant measure \(\omega\) on \(E(\mathbb R)\) such that
\[
 \boxed{\quad
 \int_{\mathbb R^3}^{\rm osc} \mathrm e(aD(x,U))\,dx
       =\frac{1}{3|a|}\int_{E(\mathbb R)}
                    \mathrm e(aN_{d(\xi)}(U))\,d\omega(\xi).
       \quad}                                                       \tag{5}
\]
The left side uses any smooth compactly supported cutoff \(w(x/R)\)
equal to one near zero, with \(R\) tending to infinity. No limit is
taken on the right. In particular, writing \(M=\int_E d\omega\),
one has \(M/3=(\int_{\mathbb R}^{\rm osc}\mathrm e(x^3)\,dx)^3\) by
taking \(U=0\).

Here is a proof including the logarithmic regularization. Put
\(f(v)=\det B_v\). On the projective plane with chart \(v=(v_1,v_2,1)\)
use the density \(|dv_1\,dv_2|/|f(v)|\), independent of the choice
of affine chart by homogeneity. It has a simple pole along \(E_v\).
Its absolute residue, pulled back to \(E\) by the kernel isomorphism,
is \(\omega\). This is the absolute value of a nonzero regular
differential on a smooth plane cubic. Indeed locally it is
\(|dv_1/\partial_{v_2} f|\), or the analogous second expression,
and the projective coordinate changes preserve it up to sign.
It is invariant under \(\rho\), either by translation invariance or
because the real space of regular differentials is one-dimensional
and the automorphism has odd order.

For almost every real \(n\), take a real root \(\lambda\) of
\(f_0(Z)-n\). The roots are simple outside finitely many values.
On the part of the level with eigenline \(v\notin E_v\) one has
\[
                x=B_v^{-1}(\lambda I-K(U))v.
\]
The change from \((v_1,v_2,\lambda)\) to \(x\) has absolute Jacobian
\(|f_0'(\lambda)|/|f(v)|\). In fact after multiplication by \(B_v\)
the derivative columns are \(-Y e_1,-Y e_2,v\), where
\(Y=A(x,U,0)-\lambda I\) kills \(v\).
Their determinant equals \(\operatorname{tr}Y^\#=f_0'(\lambda)\)
since \(v_3=1\) and the columns of \(Y^\#\) are multiples of \(v\).
Changing \(\lambda\) to \(n\) cancels this numerator. The omitted
centers give at most finitely many lines on each such level, hence
no density. The argument uses one root throughout each open interval
with simple roots. The parametrization for any such branch is
one-to-one away from the omitted sets.

Let \(I_R(n)\,dn\) denote the pushforward by \(D\) of Lebesgue
measure in \(\|x\|\le R\), with the Euclidean norm. We have proved
that \(I_R(n)\) is the projective-plane integral of the density above
with restriction
\[
   \|B_v^\#(\lambda I-K(U))v\|\le R|f(v)|.
\]
Near the curve take local coordinates \(y,z\) with \(z=f(v)\)
in the chosen chart and insert a smooth partition of unity.
The resulting density has the form \(h(y,z)|dy\,dz|/|z|\).
At \(z=0\) the norm on the left has the form
\[
                       c(y)|\lambda-L_0(U)|,
\]
with \(c(y)>0\) smooth and independent of \(\lambda,U\).
This follows from (3) of [Pencil](Dec29FXPencil.md), since the
adjugate of \(B_v\) has image \(\xi\) and its row line is the left
null row used there. Normalize local representatives by nonvanishing
coordinates. On compact parameter ranges the norm at \(z\) differs
from its value at zero by at most \(A|z|\) for a fixed \(A\).
Thus one may squeeze the integral between the two cutoffs
\[
                  |z|\ge c(y)|\lambda-L_0(U)|/(R\pm A).
\]
In a tube of fixed width the \(h(y,0)\) term integrates explicitly.
The contribution from \(h(y,z)-h(y,0)\) tends to an integral
independent of the cutoff parameters by dominated convergence.
Outside the tubes the cutoff eventually imposes no restriction.
The possibly vanishing factor has integrable logarithm unless
identically zero, a case excluded for almost every \(n\).

The result, with a constant \(c_0\) independent of \(n\), is
\[
 \begin{aligned}
 I_R(n)-2M\log R
     &\longrightarrow c_0-2\int_E\log|\lambda-L_0(U)|\,d\omega\\
     &=c_0-\frac23\int_E\log|n-N_d(U)|\,d\omega.                     \tag{6}
 \end{aligned}
\]
For the last equality use invariance under rotation and
\(\prod_j(\lambda-L_j(U))=n-N_d(U)\).

For precision, (6) also holds as a limit of tempered distributions.
On compact \(n\)-intervals the squeeze gives a bound by a constant
plus a constant times
\(\int_E|\log|n-N_d(U)||\,d\omega\), with constants enlarged if
needed. Indeed each logarithm for \(\lambda-L_j\) is bounded above,
and their sum is the product logarithm. This bound is locally
integrable by Fubini. At large \(|\lambda|\) divide the cutoff
numerator by \(|\lambda|\). Its boundary value is then uniformly
bounded above and away from zero. The same argument with
\(R/|\lambda|\) gives
\(I_R(n)=2M\log^+(R/|\lambda|)+O_U(1)\), including bounded
\(R/|\lambda|\) by using a fixed smaller tube where the divided
numerator stays away from zero. Thus the difference on the left
of (6) grows at most logarithmically at infinity, uniformly for
large \(R\).

For \(a\ne0\) the Fourier transform of \(\log|n|\) in the stated
normalization is \(-1/(2|a|)\). This follows by integrating the
transform of \((e^{-v}-e^{-v|n|})/v\) for \(v>0\), against tests
supported away from zero. Therefore (6) gives (5) distributionally
away from zero. Replacing the sharp radial cutoff by a smooth
radial one equal to one near zero amounts to averaging sharp
cutoffs at comparable radii using the negative radial derivative.
It changes only the constant term in (6). The smooth oscillatory
integrals converge locally uniformly for \(a\ne0\), as on a dyadic
annulus of radius \(R\) the rescaled phase divided by \(R^3\)
converges smoothly to \(F\), whose gradient never vanishes there.
Two integrations by parts give \(O(R^{-3})\) after including volume.
The same estimate makes the limit independent of the choice of
smooth cutoff. This proves the pointwise formula.

## A quadratic perturbation

For example, \(U=(u,0,0)\) gives
\[
 D(x,U)=F(x)-u\big(x_1(x_2+x_3)+(x_2-x_3)^2\big),\qquad
 N_d(U)=u^3\,\frac{(d_1d_2d_3)^2}{l^3}.
\]
The ratio on the right is nonpositive over the reals.
The resulting oscillatory transform is (5), and (1) applies
at every \(p>3\) not dividing \(u\). These formulas average over
the whole three-dimensional space in \(x\). Restricting that
space to a box at the critical scale is a separate problem.

Only the finite hyperbolic elimination in (2) and the coordinate
identities in the linked files have been checked in Lean. The
remaining local analysis and the real change of variables are
paper proofs.

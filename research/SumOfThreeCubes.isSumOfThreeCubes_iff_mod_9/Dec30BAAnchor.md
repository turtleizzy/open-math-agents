# Two coherent rows below the critical exponent

This is a paper proof. It uses the Lean theorem
[finite_avoidance](UniformPrimeDenominatorTheorem.lean) and elementary
arguments over the integers and the residue rings of prime powers.
It needs no prime value theorem and no measure rigidity. The new
argument here has not been checked in Lean.

For \(n\in\mathbb Z\) write \(F(X)=X_0^3+X_1^3+X_2^3\) and
\(J(X)=(X_0^2,X_1^2,X_2^2)\). A row assigns \(T(q)\in\mathbb Z^3\)
to each positive integer \(q\), subject to
\[
         F(T(q))\equiv n\pmod{q^2},\qquad
         T(q)\equiv T(b)\pmod b \quad(b\mid q).
\]
All heights are maximum norms.

**Theorem.** Suppose \(n\not\equiv4,5\bmod9\). There is an
infinite sequence of rows \(T_i\), positive constants \(C_i\)
and pairwise coprime integers \(D_i>1\) such that
\[
 \|T_i(q)\|_\infty\le C_i q\sqrt{k_i(q)},\qquad
        k_i(q)=\prod_{p\mid D_i}p^{v_p(q)}.                       \tag{1}
\]
In particular, writing \(C=\max_{1\le i\le m}C_i\) for any
initial list of length \(m\), we have the following consequences.

* For every \(q\), some \(i\le m\) satisfies
  \(\|T_i(q)\|_\infty\le C q^{1+1/(2m)}\). **Two fixed rows**
  suffice for exponent \(5/4\).
* For every \(r\ge1\), given any \(r\) moduli, **one** of the
  first \(r+1\) rows satisfies the \(5/4\) bound at all of them,
  all their positive powers and all products of those powers.
  In particular this gives the critical bound \(Cq^{4/3}\)
  simultaneously on the same set.
* For every set of \(r\) primes one of the first \(r+1\) rows
  satisfies the **linear** bound \(Cq\) at every modulus supported
  on that set.

Indeed \(\prod_{i\le m}k_i(q)\mid q\), and at most one \(i\)
can have \(k_i(q)>\sqrt q\) at a given \(q\). The functions
\(k_i\) are completely multiplicative. A set of \(r\) primes
can meet at most \(r\) of the denominator supports.

Conversely, even one row implies the condition on \(n\bmod9\)
by taking \(q=3\). The zero row handles \(n=0\), taking for
instance distinct primes as the \(D_i\) in that case.

The choice among the rows can depend on the moduli. The
[logarithmic list theorem](Dec30RN.md) also controls short
directions, which (1) does not. Our rows have a fixed tangent
plane and hence a short polar direction along many moduli.
This distinction is important in attempts to recover an integral
point.

## A rational point and its integral plane

Assume \(n\ne0\). Take a positive integer \(M\) divisible by
\(6|n|\). By [finite_avoidance](UniformPrimeDenominatorTheorem.lean)
choose \(A\in\mathbb Z^3\) and \(D>1\) with
\[
    F(A)=nD^3,\qquad (D,M)=1,\qquad (A_j,D)=1\quad(0\le j<3).
\]
Negating both \(A,D\) handles a negative denominator in that
theorem. At each iteration include all preceding denominators
as factors of \(M\). We construct one row for this anchor.

Set \(g=\gcd(A_0^2,A_1^2,A_2^2)>0\). Then \(g\mid F(A)\)
and \((g,D)=1\), so \(g\mid n\). With
\[
           C=J(A)/g,\qquad a=nD^2/g,\qquad
           \mathcal H=\{Z:C\cdot Z=a\},
\]
the plane \(\mathcal H\) is integral with primitive normal and
contains \(A/D\). Fix an integral origin \(Z_*\in\mathcal H\)
and an integral basis of its difference lattice
\(K=\ker(C:\mathbb Z^3\to\mathbb Z)\). This basis, together with
any integral vector pairing to one with \(C\), is unimodular.
It therefore also works over every \(\mathbb Z_p\) and every
residue ring.

Write \(\Delta=\prod_{p\mid D}p\). We can arrange a basis
\(E_0,E_1\) of \(K\) with
\[
                         E_0\equiv A\pmod{\Delta}.               \tag{2}
\]
Indeed \(C\cdot A=nD^3/g\), and \(A\bmod p\) is nonzero for
each \(p\mid D\). In the initial basis the desired first vector
is thus given by a pair of residues modulo \(\Delta\) that are
not both zero at any such prime. Lift its first coordinate to a
nonzero integer \(x\). Lift the second to \(y\) imposing also
\(y\equiv1\) at all prime divisors of \(x\) outside \(\Delta\).
Then \((x,y)=1\), so Bézout completes the pair to a basis.

## Choosing points at the denominator primes

For \(p\nmid D\), simply use \(U_p=A/D\). For each \(p\mid D\)
we will choose \(U_p\in\mathcal H(\mathbb Z_p)\) with \(F(U_p)=n\)
so that \(\partial_{E_0}F(U_p)\) is a unit and
\[
       \frac{\partial_{E_1}F(U_p)}{\partial_{E_0}F(U_p)}
            =\theta_p,\qquad
       \theta_p=r+\Delta\sqrt{\Delta^2+1}\ \text{ in }\mathbb Z_p .
                                                                    \tag{3}
\]
Here \(r\in\mathbb Z\) will be the same at all those primes,
and the square root means a chosen lift of \(1\bmod p\). Such
a lift exists by simple root lifting as \(p>3\). We write
\(\partial_E F(X)=3J(X)\cdot E\).

Fix \(p\mid D\). Modulo \(p\), the plane becomes the kernel
of \(J(A)\). It has basis
\[
       A,\qquad V=(A_1^2,-A_0^2,0),
\]
since \(A_2\ne0\bmod p\). In these coordinates its cubic is
\[
  f(s,t)=F(sA+tV)=\alpha st^2+\beta t^3,\qquad
  \alpha=-3A_0A_1 A_2^3,\qquad \beta=F(V).
\]
Indeed the coefficients of \(s^3,s^2t\) vanish, and that of
\(st^2\) is \(3A_0 A_1(A_0^3+A_1^3)\). Since \(\alpha\) is a
unit, take \(t=1,\ s=(n-\beta)/\alpha\), giving \(F=n\) and
\(\partial_{E_0}F=f_s\ne0\) by (2). Write
\(E_1=hA+lV\bmod p\), where \(l\ne0\). On the curve \(f=n\)
near this point the directional ratio is
\[
              h+l\frac{f_t}{f_s}
            = h+l\left(\frac{2n}{\alpha t^3}+
                                 \frac{\beta}{\alpha}\right).
\]
Its derivative at \(t=1\) is \(-6ln/\alpha\ne0\). Thus the
two functions \(F\) and \(\partial_{E_1}F/\partial_{E_0}F\)
have independent differentials in the plane there.

Choose \(r\) by CRT so that its residue at each \(p\mid D\) is
this ratio at the chosen point. Then \(\theta_p\equiv r\bmod p\).
In the integral affine coordinates with origin \(Z_*\) and
basis \(E_0,E_1\), solve
\[
        F(Z)-n=0,\qquad
        \partial_{E_1}F(Z)-\theta_p\partial_{E_0}F(Z)=0 .
\]
The Jacobian is invertible modulo \(p\) by the preceding computation
and the unit denominator of the ratio. One can lift one digit at
a time, solving a nonsingular two-by-two linear system for the
next digit. This gives \(U_p\) as required.

## A two-dimensional lattice of corrections

For each \(q\) put \(k=\prod_{p\mid D}p^{v_p(q)}\). Choose
\(Z_0\in\mathcal H(\mathbb Z)\) with \(Z_0\equiv U_p\bmod p^e\)
for every \(p^e\Vert q\), by CRT in the two affine coordinates,
taking both coordinate representatives between zero and \(q-1\).
Then \(\|Z_0\|_\infty\ll q\) with constants allowed to depend
on the fixed anchor and basis, and \(q\mid F(Z_0)-n\). Seek
\[
                Z=Z_0+q(xE_0+yE_1),\qquad x,y\in\mathbb Z.
\]
At each \(p^e\Vert q\) with \(p\nmid D\), the congruence
\(F(Z)\equiv n\bmod p^{2e}\) holds automatically. Indeed the
linear term at \(A/D\) vanishes identically on \(\mathcal H\),
and the remaining terms beyond the constant are divisible by
\(p^{2e}\).

At \(p^e\Vert q\) with \(p\mid D\), expansion at \(Z_0\) gives
\[
 \frac{F(Z)-n}{q}\equiv \frac{F(Z_0)-n}{q}
       +\partial_{E_0}F(U_p)(x+\theta_p y)\pmod{p^e}.
\]
Thus the conditions are one affine congruence
\(x+\theta_p y\equiv b_p\bmod p^e\) at each such prime.
Together they define a nonempty coset of the index \(k\) lattice
\[
  L_k=\{(x,y)\in\mathbb Z^2:
              x+\theta_p y\equiv0\bmod p^e\quad(p^e\Vert k)\}.
\]
For any nonzero \((x,y)\in L_k\), the integer
\[
                   (x+ry)^2-\Delta^2(\Delta^2+1)y^2
\]
is divisible by \(k\), by multiplying the local factor in (3)
by its conjugate in the expression \(x+\theta_p y\).
It is nonzero since \(\Delta^2+1\) lies strictly between
consecutive squares. Its absolute value is \(O(x^2+y^2)\).
Thus \(L_k\) has minimum \(\gg\sqrt k\).

Every coset has a representative of norm \(O(\sqrt k)\).
Indeed among the pairs in \([0,\lfloor\sqrt k\rfloor]^2\)
two have the same image modulo \(L_k\), so a shortest Euclidean
vector \(v\) has length \(O(\sqrt k)\) as well. It is primitive
in \(L_k\), so complete it to a lattice basis \(v,w\). The
orthogonal projection of \(w\) away from \(v\) has length
\(k/|v|\ll\sqrt k\). Reduce its parallel component to length
at most \(|v|/2\) by subtracting a multiple of \(v\). Both
basis lengths are now \(O(\sqrt k)\), proving the assertion by
rounding in this basis.

Choose such \(x,y\) for the required affine congruences and set
\(T(q)=Z\). We have \(q^2\mid F(T(q))-n\) and the bound (1).
All representatives satisfy \(T(q)\equiv U_p\bmod p^{v_p(q)}\),
so they are compatible under divisibility. This proves the theorem.

## Scope

Even an arbitrary lift at each \(p\mid D\) from the nonsingular
point of \(F=n\) in the plane suffices to solve one congruence
in \(x\) with \(y=0\) and \(0\le x<k\). That simpler construction
gives \(O(qk)\), hence three rows at the critical exponent.
The quadratic choice improves the power of \(k\) to \(1/2\).

For \(q\) prime to \(3nD\) the fixed nonzero vector \(J(A)\)
lies along \(J(T(q))\bmod q\). Its length divided by \(q^{2/3}\)
tends to zero along those moduli. Therefore a lower bound on
normalized polar minima cannot be read off from this construction.
One row with a uniform bound \(O(q^{4/3})\) at every modulus
remains a different question. This proof does not construct such
a row or an integral solution of the original cubic equation.

## Averages for one fixed row

Write \(D=D_i,\ k=k_i(q),\ C=C_i\), and \(r=\omega(D)\).
At most
\[
                 O_D\big(X^{1/3}(1+\log X)^{r-1}\big)
\]
positive integers \(q\le X\) can fail the bound
\(\|T_i(q)\|_\infty\le C q^{4/3}\). Indeed a failure requires
\(q=kb\) with \(b<\sqrt k\). For a fixed \(k\) there are
at most \(\min(\sqrt k,X/k)\) possibilities. In each dyadic
interval up to \(X\) there are \(O_D((1+\log X)^{r-1})\)
possible \(k\), by fixing the exponents at all but one prime.
Sum the resulting geometric series on either side of \(X^{2/3}\).

The untruncated normalized moments of each order \(0<t<6\)
can even tend to zero along multiplicative Følner laws. Start
with a uniform integer \(q\) in \([X,2X]\). By (1),
\[
 \mathbb E\left(\frac{\|T_i(q)\|_\infty}{q^{4/3}}\right)^t
   \ll_{i,t} X^{-t/3}
       \sum_{\substack{k\le2X\\p\mid k\Rightarrow p\mid D}}
                    k^{t/2-1}
   \ll_{i,t} (1+\log X)^r
                 \big(X^{-t/3}+X^{t/6-1}\big).
\]
Multiply \(q\) by an independent integer \(m\) with independent
prime exponents uniform from zero through \(\lfloor\log\log X\rfloor\)
for primes up to \(\log\log X\), and zero elsewhere. Then
\(m\le X^{o(1)}\) uniformly, and the product law is asymptotically
invariant under multiplication by each fixed positive integer.
In the bound from (1) the moment cost is at most \(m^{t/6}\),
so the same vanishing holds. These laws allow escape of the
linear lattices. In fact \(k(qm)\) is \(X^{o(1)}\) in probability
in the sense that it exceeds \(X^\epsilon\) with probability
tending to zero for every fixed \(\epsilon>0\). This follows
by bounding each of the finitely many valuations separately.
The polar vector \(k(qm)J(A)\) is along the local gradient
modulo \(qm\), and its normalized length tends to zero.

For a different result using **one fixed law** of rows and every
large modulus individually, see [Dec30BAMixing](Dec30BAMixing.md).

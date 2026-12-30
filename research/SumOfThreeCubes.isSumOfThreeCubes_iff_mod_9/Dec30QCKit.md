# A finite choice of compatible rows at exponent \(4/3\)

Let \(F(x)=\sum_i x_i^3\), \(J(x)=(x_i^2)_i\), and use the maximum norm.
A **row** assigns a triple \(T(q)\in\mathbb Z^3\) to each \(q\ge1\), with
\[
 q^2\mid F(T(q))-n,\qquad T(q)\equiv T(m)\pmod{\gcd(q,m)} .
\]

**Theorem.** Fix \(n\in\mathbb Z\setminus\{0\}\) and \(r\ge0\).
Then \(n\not\equiv4,5\bmod9\) if and only if there exist
\(C>0\) and a list of at most
\[
             (r+1)\frac{3^{r+1}-1}{2}
\]
rows such that for every set \(S\) of at most \(r\) primes, one row
of the list has **both** bounds
\[
 \|T(q)\|^3\le Cq^4,\qquad
 q\le C\|v\|^3 \quad
   (0\ne v\in\mathbb Z^3,\ q\mid 3J(T(q))\cdot v)
                                                               \tag{1}
\]
simultaneously for **all** positive integers \(q\) supported on \(S\).
For each \(p\in S\) this very row also satisfies
\[
     (p^j)^4 \le 8 C p^4\|T(p^j)\|^3
                        \quad\text{for arbitrarily large }j .
                                                               \tag{2}
\]

The case \(r=3\) uses at most 160 rows, with a single choice valid
throughout any prescribed prime octant and its faces. Distinct octants
may require distinct choices, and \(C\) can be large. The small constant
and simultaneous compatibility across all octants in
[the three-prime recovery criterion](Dec29ICNOctant.md) remain open.
Neither summing cubes integrally nor ruling that out follows from (1).

The proof in Lean 4.33.1 is unconditional. The main declarations in
namespace `ThreeCubesResearch.QC.Kit` are
[finite_iff](Dec30QCKitFinite.lean), [Menu](Dec30QCKitMenu.lean),
[Bounds, Row and Sharp](Dec30QCKitRow.lean),
[Row.gcd](Dec30QCKitMenu.lean) and [often](Dec30QCKitGap.lean).
The chosen Lean representatives have an unused value at \(q=0\).
The axiom reports use only `propext`, `Classical.choice`, `Quot.sound`
or subsets thereof. The ingredient
[finite_avoidance](UniformPrimeDenominatorTheorem.lean)
has no hypothesis about prime values.

## A point over each pure cubic field

For **any** noncube \(c\in\mathbb Z\), write \(\theta^3=c\).
Choose any positive integer \(M\). We construct \(X(\theta)/W(\theta)\)
on \(F=n\) with integral polynomial coefficients, denominator norm
\(\Delta\ne0\) coprime to \(M\), and the three squared coordinates
independent over \(\mathbb Q\). This is
[choose_branch](Dec30QCKitChoose.lean) with the identities
[cube_eq and track](Dec30QCKitBranch.lean) and
[disc_zero](Dec30QCKitRaw.lean). Only integer polynomial identities
and congruences are used in Lean.

Take \(A,D\) with \(F(A)=nD^3\), \(|D|>1\), and \(D\) coprime to
\(2M\) and each \(A_i\), using finite avoidance. In particular
\(A_2\ne0\) and \(s=A_0+A_1\ne0\). For a sufficiently large positive
multiple \(m\) of \(2Ms\), put
\[
 K=3ncm^3,\quad H=1-K+K^2,\quad U=3mH,\qquad
 B=(1+K^3,3K-1-K^3,3K(1-K)).
\]
The Richmond identity gives \(F(B)=9KH^3=ncU^3\). Set
\(E=A\cdot J(B)\), \(G=B\cdot J(A)\), \(u=Ut\).
As \(B\equiv(1,-1,0)\bmod m\), the polynomials
\[
 \alpha=(E-nDu^2)/s,\qquad \beta=(G-nD^2u)/s
\]
have integer coefficients. The secant construction is
\[
 X=\alpha A-\beta B,\quad W=D\alpha-u\beta=(DE-Gu)/s ,
 \qquad F(X)-nW^3=\beta^3 n U^3(t^3-c).
\]
This identity after cancellation also works modulo powers of primes
dividing \(s\). We have \(W\equiv D\bmod 2M\) coefficientwise, hence
\(\Delta=(DE/s)^3-c(UG/s)^3\equiv D^3\bmod 2M\).

Let \(R_i\in\mathbb Z^3\) be the coefficient vector of
\((sX_i(t))^2\bmod(t^3-c)\) in increasing degree. Compute these
squares first in \(u\), using \(u^3=U^3c\), and call the resulting
matrix \(R'\). Its determinant modulo \(m\) is
\[
         2 A_2^2 n^3 D^6 s^4 ,
\]
by substitution of \(B=(1,-1,0)\), \(U=0\). Choosing \(m\) larger
than the absolute value of this nonzero number ensures
\(\det R=U^3\det R'\ne0\).

## The lattice estimate at every supported modulus

Use all primes \(p\nmid\Delta\) for which \(c\) is a unit cube modulo
\(p\), requiring a unit cube modulo \(9\) at \(3\). The elementary
[lift](Dec30QCKitLift.lean) chooses compatible roots at every power.
At \(3\) the step from \(t\) to \(t+3^j a\), \(j\ge1\), adjusts
precision \(3^{j+1}\) to \(3^{j+2}\). By CRT choose compatible
roots \(t\) modulo \(q^2\) for all supported \(q\). The norm condition
makes \(W(t)\) a unit, so we get centers \(x\equiv X(t)/W(t)\bmod q^2\).
They satisfy
\[
 F(x)\equiv n\bmod q^2,\qquad
 R_i\cdot h\equiv (sW(t))^2 x_i^2\bmod q,\quad h=(1,t,t^2).
\]

For \(L=\lceil q^{1/3}\rceil\) the pigeonhole principle gives
\(w\ne0\), \(\|w\|\le L\), \(w\cdot h\equiv0\bmod q\).
Then \(w,J_cw,J_c^2w\), with
\(J_c(a,b,d)=(cd,a,b)\), have the same vanishing and their determinant
is the nonzero field norm of \(w_0+w_1\theta+w_2\theta^2\).
Map these **rows** to \(s^2 w\,\operatorname{adj}(R)\) and its two
analogues. All three are independent and annihilate \(J(x)\bmod q\)
by canceling \(W(t)^2\). Their sizes are \(O_{c,R,s}(L)\).
Reducing \(x\) modulo \(q\) times their span over \(\mathbb Z\) gives
\(T(q)\) of size \(O(qL)\), preserving the class modulo \(q\) and
\(F(T(q))\bmod q^2\) by Taylor expansion.

Conversely if \(q\mid 3J(x)\cdot v\) and \(v\ne0\), then
\(w=3vR\ne0\) and \(w\cdot h\equiv0\bmod q\). The determinant of
the three shifts of this \(w\) is a nonzero multiple of \(q\), hence
\(q\ll_{R,c}\|v\|^3\). The same holds at \(T(q)\). This proves both
bounds on this support, as formalized by [Branch.row](Dec30QCKitRow.lean).

## Choosing the supports before the moduli

Take \(k=r+1\) distinct primes \(a_i\equiv2\bmod3\). For
\(x\in\mathbb F_3^k\) let \(c_x=\prod a_i^{x_i}\) with exponents in
\(\{0,1,2\}\). Use one direction \(d\) from each pair \(\{d,-d\}\)
of nonzero vectors. Each \(c_d\) is a noncube.

For a given prime \(p\), give each \(x\) one of three labels. At
\(p=a_i\) use \(x_i\). Equality of labels then forces \(d=x-y\)
to have zero \(i\)th coordinate, so \(c_d\) is a unit cube modulo this
inert prime. At other primes take the cubic class of \(c_x\) among
units, using the three classes modulo \(9\) at \(3\). Equal labels
give \(c_x c_y^2=c_{x-y}t^3\) for an integer \(t\) prime to \(p\),
so again \(c_{x-y}\) has a local root. For at most \(r\) given primes
there are at most \(3^r\) label tuples for \(3^{r+1}\) vectors.
A collision, oriented to the chosen representative, supplies a single
direction that works at all of them. See
[Base.tests](Dec30QCKitCover.lean) and [Tests.cover](Dec30QCKitRays.lean).

For each \(c_d\) take \(r+1\) branches with pairwise coprime norms,
possible by finite avoidance. Each prime can spoil at most one of
these norms, so at least one branch still works. This argument also
gives compatible data on each separate prime axis. Fill the remaining
primes for each row by [Row.complete](Dec30QCKitGlobal.lean), using
CRT without changing any of its previously supported representatives.
Take a common maximum or larger constant for the finite list.
Necessity follows already from \(q=3\).

Finally, at any \(p\) in a selected \(S\), the sequence \(T(p^j)\)
cannot stabilize. A constant triple admits a nonzero integral
orthogonal vector to its squared coordinates, violating (1) at large
powers. At a change, \(T(p^{j+1})-T(p^j)=p^j v\) with \(v\ne0\);
the square precision implies \(p^j\mid3J(T(p^j))\cdot v\).
The second bound in (1) now gives
\(p^{4j}\le C\|T(p^{j+1})-T(p^j)\|^3\). The larger of the two
norms gives (2).

## Lean replay

With the repository objects for `Dec29FXMeshLevel`, `Dec28SpinFrame`,
`UniformPrimeDenominatorTheorem` and `Dec26MAHallField` available, the
new modules in one dependency order have prefix `Dec30QCKit` and suffixes

```
Norm Map Transfer Upper Lower Raw Branch Point Rich Choose
Lift CRT Bases Row Color Rad Rays Pack Cover Global Menu Finite Gap
```

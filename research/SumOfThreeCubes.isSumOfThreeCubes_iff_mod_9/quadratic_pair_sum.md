# Quadratic pair sums on the cubic surface

Let \(n\) be a rational noncube with no rational solution of \(2u^3+w^3=n\). Then a rational parametrization of \(x^3+y^3+z^3=n\) cannot have a nonconstant pair sum of degree one or two over \(\mathbf Q\). This applies to 114 by the symmetric obstruction modulo 19. The result complements the corresponding restriction on the individual coordinates. [Symmetric obstruction in Lean](SymmetricPellObstruction.lean) · [Quadratic third-coordinate argument](quadratic_third_coordinate.md)

Write \(s=(x+y)/2\), \(u=(x-y)/2\). Then \(6s u^2=n-2s^3-z^3\). For any nonconstant \(s\), this gives a finite rational point \((X,Y)=(-gz,g^2u)\) on the elliptic curve

\[
E_g:\quad Y^2=X^3+g^3(n-2s^3),\qquad g=6s .
\]

Work over \(K=\mathbf Q(s)\). The same argument applies to \(g=6s q(s)\) for every squarefree polynomial \(q\) of degree at most two, with any rational nonzero leading coefficient. All these curves have the same cubic two-division field \(L=K(v)\), where \(v^3=2s^3-n\). It is the function field of the symmetric smooth plane cubic \(S\) written as \(2s^3+(-v)^3=n\). Its points at infinity have slope \(\sqrt[3]2\) and its rational affine locus is empty. A closed point of degree two would give a rational point by taking the third intersection with the line through its two conjugates. Thus \(S\) has no points of degree one or two.

For a finite \(K\)-point the two-descent element is \(X-gv\in L^*/L^{*2}\), whose norm is \(Y^2\). Its valuations are all even, as follows.

- At any finite root of \(g\) the residue field has degree at most two. The reduced cubic for \(v\) is irreducible there by the preceding point obstruction, so there is just one place of residue degree three. At infinity the residue of \(v/s\) gives the same conclusion.
- At a root of \(n-2s^3\) the cubic extension has one totally ramified place of residue degree one. This root cannot be a root of \(g\).
- At all other places, \(g\) is a unit and the cubic for \(v\) is separable with unit constant term. If \(X\) has a pole, its order is even by the short Weierstrass equation. If \(X\) is integral, at most one place has \(X-gv\) of positive valuation. That place corresponds to the simple root \(X/g\) in the residue field and has residue degree one.

The norm-square rule gives evenness in each case. The half-divisor is rational of degree zero on \(S\). Its divisor class has order dividing two. The Jacobian of the diagonal cubic has a short model \(y^2=x^3-1728n^2\), which has no rational two-torsion since \(n\) is a noncube. The half-divisor is consequently principal, with a rational defining function by Hilbert 90. Hence \(X-gv=b h^2\) for \(b\in\mathbf Q^*\), and the norm implies that \(b\) is a rational square. The two-descent homomorphism has kernel \(2E_g(K)\), so \(E_g(K)=2E_g(K)\). Finite generation gives rank zero. The simple zero of the short coefficient at any root of \(n-2s^3\) gives a geometric fiber of type II. Its component group is trivial, the connected reduction is additive and the formal group in characteristic zero has no torsion. Thus \(E_g(K)\) consists of the identity. [Complete two-descent for function fields](https://arxiv.org/abs/2306.11353) · [Jacobian of a diagonal cubic, Fisher, Lemma 3.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/ceselmer.pdf#page=3)

A degree-one pair sum gives \(\mathbf Q(t)=K\). A degree-two pair sum gives \(\mathbf Q(t)=K(\sqrt{q})\) for such a \(q\), since a double cover of projective lines has two geometric branch points. Rational rank over this extension equals the sum of the ranks of \(E_{6s}\) and \(E_{6s q}\), both zero. The same type-II fiber remains after base change, since its degree-three base point cannot be a branch point. Hence the extension has no finite point either. This is a mathematical proof using elliptic-curve descent. Its geometric steps have not been formalized in Lean.

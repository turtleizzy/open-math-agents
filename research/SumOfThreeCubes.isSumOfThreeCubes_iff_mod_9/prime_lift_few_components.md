# Three-cube polynomial lifts of thin prime families

Let G be a nonconstant squarefree polynomial over ℚ in two variables r,s whose geometric generic fiber is integral. Suppose its zero set over ℂ has at most two irreducible components and the smooth projective normalization of each has no nonconstant map to the Fermat elliptic curve E. Then every polynomial identity
```
X₁(r,s)³+X₂(r,s)³+X₃(r,s)³=G(r,s)
```
factors as `Xᵢ=Pᵢ(G)`, with `Pᵢ∈ℚ[T]` and `ΣPᵢ(T)³=T`. In particular rational components qualify. This is a paper proof.

## The logarithmic form

The three coordinate polynomials are relatively prime since a common irreducible factor would have its cube dividing the squarefree G. They define a rational map `φ=[X₁:X₂:X₃]` from the projective plane to the projective plane. In target homogeneous coordinates `(x,y,z)`, consider the two-form
```
(x dy∧dz + y dz∧dx + z dx∧dy)/(x³+y³+z³).
```
It has a simple pole along the smooth Fermat curve E and is everywhere else regular. If φ is dominant, its pullback is nonzero in characteristic zero. At the generic point of every source divisor, properness of the target extends φ. If the divisor maps into E, use a local equation l for E. Its pullback is a uniformizer to a positive power times a unit. Thus the pullback of the log form has at most a simple pole, and its residue is the order of contact times the pullback of the residue one-form on E.

On the affine plane the only possible such divisors are the components of `G=0`, by relative primeness. If one maps into E, it maps constantly by hypothesis; the residue vanishes and the pole is removable. At the source infinity line there can be at most a simple pole. There are no nonzero projective-plane two-forms with at most a simple pole on a line, since `K_{ℙ²}+line=−2 line`. Smoothness extends sections regular at all codimension-one points. This contradicts dominance. A constant projective image would make G a constant times a polynomial cube, also impossible. The projective image is therefore a rational curve over the complex numbers, because restricting the rational map to a general affine line produces a nonconstant map from the projective line.

## Counting the factors on that rational curve

Work over the algebraic closure of ℚ. Parametrize the normalization of the image by the projective line, with coordinate polynomials `Aᵢ(U,V)` homogeneous of a common degree e≥1 and with no common projective zero. Write the rational parameter on the source as `U/V` with relatively prime polynomials. The specialized `Aᵢ(U,V)` have no common irreducible divisor: reduction at such a divisor would yield a common projective zero over its residue function field. Two relatively prime polynomial tuples giving the same projective point over the function field differ by a nonzero scalar. Hence, up to that scalar, `Xᵢ=Aᵢ(U,V)`.

The nonzero homogeneous binary form `ΣAᵢ³` has precisely 3e linear factors over the algebraic closure, counted with multiplicities. If all their specializations at U,V were nonconstant, the number of irreducible factors of G with multiplicity would be at least 3e. Thus some nonzero linear combination of U,V specializes to a nonzero constant when G has at most two factors. Since `U/V` varies, U and V must then be affine-linear polynomials in a single nonconstant polynomial W on the plane. Consequently G and all the coordinates belong to `ℚbar[W]`. Geometric integrality of the generic G-fiber says that `ℚbar(G)` is algebraically closed in the plane's function field. Thus `ℚbar(G)=ℚbar(W)`, and the polynomial giving G from W has degree one. This proves the asserted factorization over the algebraic closure. Uniqueness of a polynomial in a transcendental G descends its coefficients to ℚ.

## Quartic primes and polynomial substitutions

Let `f(r,v)=ar²+brv+cv²` be a nonsingular rational binary quadratic form with a nonzero, and let g be any nonconstant univariate rational polynomial. The polynomial `G(r,s)=f(r,g(s))` has exactly two distinct geometric components, which are the two rational graphs `r=αᵢg(s)`. Its generic fiber is geometrically integral. Completing the square gives
```
(2ar+b g(s))²=(b²−4ac)g(s)²+4aT.
```
Over the algebraic closure of the field of rational functions in T the right side has positive degree and simple roots. A common zero with its derivative would require a zero of g or a critical point of g, neither compatible with a transcendental T. Thus it is not a polynomial square. The theorem applies for every degree of g, including the split quadratic case. Multiplication by any fixed nonzero rational factor is absorbed into f.

This covers the prime sequences `r²+s⁴`, general admissible `f(r,s²)`, and `r²+(s²+1)²`. For `r²+(s³+t³)²`, specializing t to a rational constant yields a universal polynomial identity as well. In fact the whole identity factors through this target: apply the result over `ℚ(t)` with s variable and over `ℚ(s)` with t variable. Since `s,t,G` are algebraically independent, `ℚ(t,G)∩ℚ(s,G)=ℚ(G)` in their compositum. Surjectivity at `s=t=0` over the algebraic closure makes that univariate factor polynomial. These deductions concern possible polynomial maps into the three-cube level, independently of the proven prime counts. [Friedlander and Iwaniec](https://arxiv.org/abs/math/9811185) · [Xiao, Theorem 1.1](https://msp.org/ant/2024/18-9/ant-v18-n9-p02-p.pdf#page=4) · [Merikoski's nonhomogeneous prime theorems](https://arxiv.org/abs/2112.03617)

A rational lift taking integral values on more than `X^(2+δ)` input pairs along unbounded boxes `|r|≪X², |s|≪X` for a fixed δ>0 must also be polynomial. The denominator-divisor proof is given in the [square-plus-fourth-power note](quartic_prime_lift_rigidity.md#rational-formulas-on-a-positive-proportion-of-the-prime-inputs). In particular it applies to a lift integral on a fixed positive proportion of the Friedlander–Iwaniec prime inputs.

## Binary cubic prime values

Let G now be an irreducible rational homogeneous binary cubic. Its zero divisor consists of three distinct geometric lines. The log-form proof still gives a projective curve image. If a linear combination of U,V in the factorization is constant, the previous proof still yields `Xᵢ=Pᵢ(G)`. The generic G-fiber is geometrically integral: its projective closure `G(r,s)=T w³` is smooth because the three roots of the binary cubic are simple and T is nonzero. Otherwise every one of the 3e factors specializes to a nonconstant polynomial. Since G has only three distinct linear factors, one gets e=1, and each of the three specialized factors is a scalar multiple of a distinct linear factor of G. Two arise from independent forms in U,V, so U,V, and hence every Xᵢ, are linear. This gives the exact alternative for polynomial lifts of the Heath-Brown–Moroz binary cubic prime families. [Heath-Brown and Moroz, Theorem 2.1](https://ora.ox.ac.uk/objects/uuid%3Ae1fc87e1-42f5-4827-9b1e-acbc13c8bc99/files/m55653d0698350e03b318cdbb5ef1eccc#page=4)

## All squarefree homogeneous targets

Let G be any nonconstant squarefree homogeneous form of degree d in at least two variables, over ℚ. Every polynomial triple with sum of cubes G satisfies one of two alternatives:

* Each nonzero coordinate is homogeneous of degree d/3, and 3 divides d.
* Each coordinate equals `Pᵢ(G)` with `Pᵢ∈ℚ[T]` and `ΣPᵢ(T)³=T`.

First take a squarefree binary form. Its d geometric linear components ensure the projective-image argument still applies in every degree. A constant specialization of a factor of `ΣAᵢ³` gives the second alternative. As above, the generic level is geometrically integral: its plane projective closure `G(r,s)=T wᵈ` is smooth, with simplicity of all d roots at infinity. Otherwise every specialized factor is nonconstant. Since G is squarefree, all 3e linear factors at the parameter stage are distinct. Each of their specialized polynomials in r,s divides G up to a nonzero scalar and is therefore homogeneous. Choose three distinct such factors, the third a linear combination of the first two with both coefficients nonzero. Their homogeneity forces the degrees of the first two to be equal. Inverting their coefficient matrix shows U,V are homogeneous of the same degree. Thus `Xᵢ=Aᵢ(U,V)` are homogeneous with the same degree for every nonzero coordinate, which must be d/3.

For more variables, the restriction of G to a general two-dimensional vector subspace is a squarefree binary form: a general projective line meets the reduced hypersurface in its smooth locus and transversely. If the triple has a nonzero homogeneous component of degree different from d/3, that component stays nonzero on a general plane. On such planes the binary result forces the second alternative. In particular each nonzero component `X_{i,m}` has `d | m` and restricts to a scalar times `G^(m/d)`. Fix a general vector v with `G(v)≠0` and at which all the finitely many nonzero components are nonzero. For a general plane through v the transverse condition still holds: projection of the reduced hypersurface away from v to the space of lines through v is generically separable on each of its components. Evaluation at v fixes each scalar as `X_{i,m}(v)/G(v)^(m/d)`. The general planes through v cover a dense set, giving the same polynomial identities on the ambient space. The resulting polynomials in G descend to ℚ by uniqueness. If no component of degree different from d/3 occurs, the first alternative already holds.

On a fixed cone bounded away from `G=0`, the homogeneous alternative gives `max|Xᵢ|=O_G,X(|G|^(1/3))`. In particular this obstruction includes homogeneous incomplete norm forms in more variables, as well as binary cubics, for any fixed polynomial lift intended to enlarge prime directions on such a cone. The known analytic prime theorems apply to specific forms and ranges. [Maynard, *Primes represented by incomplete norm forms*](https://arxiv.org/abs/1507.05080)

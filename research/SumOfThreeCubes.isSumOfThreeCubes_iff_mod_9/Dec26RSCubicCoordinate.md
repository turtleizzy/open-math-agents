# Excluding cubic polynomial coordinates, including the level 114

The [trace argument](Dec27Trace.md) now removes the auxiliary prime
from the theorem below. It uses the exclusion of the all-distinct
case in §§2–4.

Let \(n\) be rational with \(v_3(n)=1\). Suppose
\(H(t)\in\mathbb Q[t]\) has degree three and there are
\(x,y\in\mathbb Q(t)\) such that
\[
                         x^3+y^3+H^3=n .                         \tag{1}
\]
Assume only that \(H\) takes a **3-integral** value at some
rational argument. This argument can be a pole of \(x\) and \(y\).

**Theorem.** This is impossible if any prime
\(p\equiv1\bmod3\) at which \(2\) is a noncube satisfies
\(3\nmid v_p(n)\). In particular it is impossible at
\(n=114=3\cdot2\cdot19\), using \(2^6\equiv7\bmod19\).

The test on the level is satisfied for a density-one subset of
the positive integers of valuation one at three. For example
the primes splitting in the Eisenstein field but inert over
it in the splitting field of \(X^3-2\) have positive Dirichlet
density by [Chebotarev's theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6). Their reciprocals diverge, and the events
\(v_p(n)=1\) at any finite list of them are independent under
natural density, also after fixing the residue modulo nine.

For **every** level of valuation one at three there are the
following additional necessary conditions.

1. In a rational affine parameter \(H=At^3+t+c\) with
   \[
         v_3(c)=-d,\qquad v_3(A)=2d-3,\qquad d\ge4 .
   \]
   There is a critical point in \(\mathbb Q_3\) with
   \(3\)-integral critical value. In particular no 3-integral
   center \(c\) works, independently of the leading coefficient.
2. For \(\theta^3=n\) real and \(L=\mathbb Q(\theta)\), some
   \(\beta\in L\) satisfies \(H(\beta)=\theta\) and, writing
   \(M\) for its monic minimal polynomial,
   \[
                    \frac{3\theta^2 H'(\beta)}{M'(\beta)}
                                      \in L^{\times3}.             \tag{2}
   \]

This is a proof on paper. [Lean checks](Dec26RSCubicArithmetic.lean)
the conjugate-product identities (4) and (5) and the two local
curve equations, together with the noncube test modulo 19.
The proof uses the
[cyclic residual theorem](Dec26CyclicResidual.md),
[three-isogeny descent](Dec26RSNoSection.md),
[local function-field exclusions](Dec26RSResidualValuation.md)
and the local cube tests proved below. For the earlier restrictions
at 114 see [the split charts](split_cubic_charts.md). The present
result treats polynomial coordinates, with arbitrary poles on
the two companions. No conclusion about isolated triples is implied.

## 1. Descent alternatives

Use \(J^2=-3,\ \omega=(-1+J)/2,\ F=\mathbb Q(J),\ K=F(\theta)\).
Write \(D=n-H^3\). Its nine roots are simple since a critical
value of \(H\) cannot have degree three. By the cyclic residual
theorem \(D\) is reducible over \(F\). To apply the result to
a rational \(n\) or a 3-integral specialization, clear the
denominators of \(n\) and of that specialized value of \(H\)
by a common scaling prime to three, scaling the level cubically.

Over \(F\) all irreducible factors have degree divisible by three,
since the field of a root contains \(K\). There is therefore a
monic cubic factor, and at least one such factor is rational
by conjugation. A root above \(\theta\) of a rational cubic factor
belongs to \(L\) by the degree. In particular there is always a
preimage \(\beta\in L\).

Use §§2–3 of [the descent](Dec26RSNoSection.md) with \(D\)
of degree nine, using \(t^6,t^9\) in place of \(t^{12},t^{18}\)
at infinity. Recall the following consequences, with
\(a=4D,\ b=12JD\). On \(y^2=x^3+d^2\) for \(d=a,b\), consider
the class of \(y+d\) at rational-function points over
\(\mathbb Q(t)\) with nonzero abscissa. Work modulo cubes in
\(\mathbb Q(t)\) for \(a\), in \(F(t)\) for \(b\).

* Representatives are constants times powers of the monic factors
  of \(D\). Write their exponents modulo three. In the \(b\) case
  conjugation negates the exponents. At a root with exponent \(i\),
  divide the class by \(D^i\). Its remaining leading residue must
  be a cube.
* The constant in the \(a\) case is a cube, by reduction at
  infinity. In the \(b\) case it is a cube times a power of
  \(\omega\). Indeed after scaling by the leading cube of \(D\)
  and the parameter powers, the reduced finite points at infinity
  have \(x=12,\ y=\pm36\) by Fermat's theorem at exponent three.
  The possible values \(\pm36+12J\) divided by
  \(24J=(-2J)^3\) are sixth roots of unity. A pole gives a
  leading cube directly from the curve equation.
* At least one class has **nonconstant exponents** on these factors.
  Otherwise all \(a\) classes are powers of \(D\), and in the \(b\)
  case the common exponent vanishes by conjugation. A constant
  \(b\) class is a cube in \(K\) by evaluation at the cubic
  factor. Its class in \(F\) must then be a power of \(n\), by
  the eigenspaces of \(\theta\mapsto\omega\theta\). Its product
  with its conjugate is a cube, so this class is trivial. The
  explicit degree-nine descent in the linked proof now rules
  out (1).

Consequently there are just two alternatives to consider.

* **Two equal exponents or two factors.** The class is of type \(a\)
  since a nonzero \(b\) exponent requires two conjugate factors
  in addition to the rational one. A unique distinguished monic
  cubic \(M\) is rational. At its root \(\beta\) over \(\theta\)
  the residue test requires (2), since the evaluated cofactor of
  \(H^3-n\) is the displayed derivative quotient. A cube root in
  \(K\) for an element of \(L\) also gives one in \(L\), by the
  quadratic extension. At every other root \(\gamma\) over
  \(\theta\), \(M(\gamma)\) is a cube in \(F(\gamma)\).
* **All distinct exponents.** All nine roots lie in \(K\).
  For the three preimages \(t_i\) of \(\theta\) put
  \(M_i(T)=\prod_{\sigma\in\operatorname{Gal}(K/F)}(T-\sigma t_i)\).
  At every \(i\) the residue test requires
  \[
            M_j(t_i)/M_k(t_i)\ \in\ \langle\omega\rangle K^{\times3}
                           \qquad (\{i,j,k\}=\{1,2,3\}).         \tag{3}
  \]
  Indeed after subtracting the exponent of \(M_i\), the other
  two exponents are opposite and nonzero.

Rational affine changes of parameter preserve these cube tests
since a monic cubic changes by a cube scaling. The same applies
to local affine changes when using local norms at three.

## 2. Local tools at three

Write \(v=v_3\). Locally \(L=\mathbb Q_3(\theta)\) and
\(K=L(J)\) have the same degrees as globally, by total ramification.
The value group in \(K\) is \(\frac16\mathbb Z\), and
\(\pi=J/\theta\) has valuation \(1/6\), with
\(\pi^3=-3J/n\).
A unit of \(K\) with residue one that is a cube times a power of
\(\omega\) cannot have any of the following forms.

* It differs from one by a term of valuation \(4/3\).
* It differs from \(1+qJ\), \(q\in\mathbb Q_3,\ v(q)\ge0\),
  by a term of valuation \(5/6\).

Indeed modulo terms of valuation at least one a cube of residue
one is \(1+b^3\pi^3\) with \(b\in\{0,\pm1\}\), proving the
second exclusion. For the first, in a cube of \(1+b\pi+O(\pi^2)\)
the term of valuation \(7/6\) is \(3b\pi\), and there is no
other term of that valuation. Multiplication by a power of
\(\omega\), in the subfield \(\mathbb Q_3(J)\), cannot cancel it.
Hence \(b=0\), and the power of \(\omega\) is then trivial.
The cube of \(1+b'\pi^2+O(\pi^3)\) differs from one either at
valuation one or at valuation at least \(3/2\), as claimed.
Here \(O(\pi^j)\) denotes valuation at least \(j/6\).
We will also use that \(1/4\) does not belong to
\(\langle\omega\rangle K^{\times3}\). Conjugation would make
the power of \(\omega\) trivial since \(\omega\) has no cube
root in \(K\). Indeed a primitive ninth root has local degree
six by the Eisenstein polynomial \(\Phi_9(T+1)\), and generates
an abelian field whereas \(K\) is nonabelian. And \(1/4\) is not a cube
in \(K\), since it is a noncube modulo nine in \(\mathbb Q_3\),
remains one in the quadratic extension, and its class is
independent of \(n\) there by valuation.

For \(b=b_0+b_1\theta+b_2\theta^2\) with coefficients in
\(\mathbb Q_3(J)\), put \(u=b-b_0\) and
\(M_b(T)=\prod_\sigma(T-\sigma b)\). The basic identity is
\[
 \frac{M_b(t)}{(t-b)^3}
     =1+\frac{3u}{t-b}
            +\frac{3(u^2-nb_1b_2)}{(t-b)^2}.                    \tag{4}
\]
The valuations of the nonzero terms \(b_i\theta^i\) are distinct,
since their fractional parts modulo \(1/2\) differ.

Two devices below handle reductions without a critical point
on the relevant scale.

* For an integral cubic \(G\) with all three roots simple on
  reduction and unit leading coefficient, the preimages \(b\)
  of \(\theta\) are integral with distinct residues. They have
  the form \(b=\alpha+\theta/G'(\alpha)+O(\theta^2)\) where
  \(\alpha\) is a root of \(G\) in an unramified extension.
  This follows by expanding the inverse series. Apply (4) at
  another preimage \(t\), extending the constants unramified
  as needed. The first nonconstant term has valuation \(4/3\),
  with leading coefficient relative to \(3\theta\) equal to
  \(1/(\overline{G'(\alpha)}(\bar t-\bar b))\). If all preimages lie in
  \(K\), their three residues are precisely \(0,1,-1\), so
  \(G'\) is constant on reduction. This makes the two leading
  coefficients distinct, excluding (3). The two-equal case is
  impossible by evaluating a single \(M_b\) at
  another preimage. The valuation-\(4/3\) test remains valid over
  any unramified enlargement, allowing Teichmüller digits from
  the enlarged residue field.
* Whenever the three local inverse branches exist over a tame
  extension on \(v(z)\ge-1/6\), use the
  [local exclusion at three](Dec26RSResidualValuation.md).
  We verify convergence below by simple-root lifting with the
  variable \(z\). Concretely if a polynomial equation in a rescaled
  variable has a simple root on reduction independent of \(z\)
  and all \(z\)-dependent coefficients have strictly positive
  valuation on the disc, the implicit inverse is a convergent
  power series there. This follows by ordinary Newton iteration
  in the ring of convergent series on the closed disc.

## 3. Three preimages with the same residue

In this section \(T\in L\) is the chosen pure cubic preimage
in coordinates where the polynomial is depressed. The other
two preimages in the split case have the form
\[
                       T_\pm=(-T\pm JR)/2
\]
where \(R^2\in L\). Write \(T=b_0+u\), with \(b_0\) rational
over \(\mathbb Q_3\) and \(u=b_1\theta+b_2\theta^2\).
We need just two cases of (3). In each, \(R\) is in \(L\)
since \(v(R)\) is a multiple of \(1/3\) and \(R^2\in L\).
Indeed otherwise \(R\in JL\), of incompatible valuation.

Set \(T_i=\sigma_i T,\ R_i=\sigma_i R\), and let \(e_j\)
be the elementary symmetric functions of the three
\[
                    d_i=(2T+T_i)/(JR_i).
\]
Up to a sign the ratio in (3) at \(T\) is
\[
                  \frac{1-e_1+e_2-e_3}{1+e_1+e_2+e_3}.
\]
For the trace and norm from \(L\) we have
\[
 \begin{aligned}
   J e_1 &=(3b_0+2u)\operatorname{Tr}(1/R)
                                      +\operatorname{Tr}(u/R),\\
   J^3N(R)e_3 &=
    27T^3-27T^2u+9T(u^2-nb_1b_2).
 \end{aligned}                                                     \tag{5}
\]
These identities follow by expanding the conjugates, or using (4).

**First case.** Suppose \(v(T)\ge0,\ v(u)=1/3,\ v(R)=0\).
Each \(d_i\) has valuation at least \(1/3\) since
\(v(T_i-T)\ge5/6\). The first trace in (5) has valuation one,
the second at least two, by taking the constant coefficient
times three in \(L\). Hence \(v(e_1)=5/6\). As \(v(e_3)\ge1\),
the ratio differs from one by valuation \(5/6\), impossible.

**Second case.** Suppose \(v(T)=0,\ v(u)=2/3,\ v(R)=1/3\).
Here \(v(e_1)\ge7/6\) by the same constant-coefficient argument,
as \(v(1/R)=-1/3,\ v(u/R)=1/3\). Each \(d_i\) has valuation
\(1/6\), and they have equal leading terms since
\(v(T_i-T)\ge7/6\) and \(R_i/R\) reduces to one. Thus
\(v(e_2)>1/3\).
In (5), \(27T^3\) can be replaced by \(27b_0^3\) with error of
valuation greater than \(10/3\). The middle term has valuation
\(11/3\) and the last term exactly \(10/3\), since \(b_2\) is a
unit and \(3\mid b_1\). The denominator has valuation \(5/2\).
Hence \(e_3=qJ+\epsilon\) with integral rational 3-adic \(q\)
and \(v(\epsilon)=5/6\). The ratio differs from \(1-2qJ\)
by valuation \(5/6\), again impossible. This finishes both
exclusions of (3).

## 4. Normalization at three

Translate to depress \(H\). Write \(H=At^3+t+c\) after a
rational scaling if the linear term is nonzero, and
\(H=At^3+c\) otherwise. Put \(m=v(A)\).

### Integral center

Suppose first \(v(c)\ge0\). In the mixed case \(m\ge1\),
put \(t=\sigma T,\ A\sigma^2=1\). Then \(H=z\) reads
\[
                         T^3+T=(z-c)/\sigma .
\]
For \(v(z)\ge-1/6\) the right side has positive valuation,
so the three inverse series are defined over a tame field
by simple-root lifting. The mixed case \(m=0\) is excluded by
the simple-reduction test of §2.

In all remaining cases \(v(\beta)=(v(\theta-c)-m)/3\).
Indeed in the mixed case \(m<0\) the linear term cannot
compete when \(v(\beta)\le0\), and if \(v(\beta)>0\) and
\(v(c)>0\), a tie would require \(v(\beta)\ge1/2\), too high
to produce \(\theta\). More directly, for \(v(c)>0\) the
linear term alone could only lead at \(v(\beta)=1/3\),
where the cubic term has strictly smaller valuation.
Thus \(v(c)>0\) would give a denominator nine for
\(v(\beta)\), impossible.

So \(c\) is a unit. The unit \(A\beta^3\) has only a constant
coefficient modulo three in \(\mathcal O_L\), by writing
\(\beta\) as a power of \(\theta\) times a unit. It cannot
supply the coefficient of \(\theta\). We must be in the
mixed case with \(m=-1\) and
\(\beta\equiv\theta+b_0\bmod3\). In the split case use §3
with \(T=\beta,\ R^2=T^2+4/(3A)\), a unit. This excludes (3).
For (2), use
\[
 M'(\beta)=3\theta^2(b_1^2+b_1b_2\theta+b_2^2\theta^2).
\]
Here \(b_1\equiv1,\ b_2\equiv0,\ b_0\equiv0\bmod3\).
The expression in (2) reduces to \(1+3A\theta^2\bmod3\)
and hence cannot be a cube.

### Center of valuation \(-d<0\)

In the mixed case \(m\ge2d\), the same substitution
\(A\sigma^2=1\) makes \((z-c)/\sigma\) integral, with constant
reduction independent of \(z\) on the required disc. This again
gives three separate inverse branches over a tame extension.

Otherwise, integrality at a rational argument \(t_0\) requires
\(m+3v(t_0)=-d\). Indeed at that scale the linear term has
strictly higher valuation, and in the mixed case the two
nonconstant terms can tie only at the higher valuation \(-m/2\).
Write \(e=(2d-m)/3\ge1,\ t=3^{e-d}T\). We now have
\[
                H=3^{-d}(aT^3+B T+c_0)
\]
with \(a,c_0\) units, \(B=3^e\) or \(0\). The preimage
\(T\in L\) of \(\theta\) is a unit.
Suppose \(aT^2+B/3\) is a unit, a condition determined by
the single possible residue \(\bar T\). If \(d\ge2\), the
three inverse series exist. In detail choose one rational lift
\(r\) with \(v(ar^3+B r+c_0)\ge d\) from the given integral
specialization. Put \(T=r+\sqrt3\,V\) and divide by
\(3\sqrt3\) in the equation for \(H=z\). On \(v(z)\ge-1/6\)
the reduction is
\[
                         aV^3+(ar^2+B/3)V=0 ,
\]
with three simple roots.

When \(d=1\), reducing the coefficients of \(\theta,\theta^2\)
in \(H(T)=\theta\) gives, modulo three,
\[
       l b_1=1,\qquad l b_2=-a b_0 b_1^2,\qquad l=a b_0^2+B/3 .
\]
These congruences themselves force \(l\) a unit, whether or
not assumed in advance. In the split case use §3 with
\(R^2=T^2+4B/(3a)\), a unit. In (2) one would need
\[
            \frac{aT^2+B/3}{b_1^2+b_1 b_2\theta+b_2^2\theta^2}
\]
to be a cube. But in its reduction after dividing by the
constant term, the coefficient of \(\theta\) is
\(2a b_0 b_1/l-b_2/b_1=3a b_0 b_1/l\), which vanishes.
The coefficient of \(\theta^2\) then compares
\(a(b_1^2+2b_0 b_2)/l\) with \(b_2^2/b_1^2\).
Their difference reduces to \(a b_1^2/l\ne0\), excluding (2).

### The remaining critical disc

It remains that \(d\ge2,\ e=1,\ B=3,\ a\equiv-1\bmod3\).
Choose \(w\in\mathbb Q_3\) with \(aw^2=-1\) reducing to
the required unit residue. Set \(C=aw^3+3w+c_0\). Then
\[
       3^d H=C+3aw(T-w)^2+a(T-w)^3,\qquad
       v(C)\ge\min(d,3)
\]
by the rational integral specialization.

For \(d=2\), comparison with \(H=\theta\) forces
\(v(C)=2,\ v(T-w)=2/3\). Indeed \(v(T-w)\ge1\) gives no
term of valuation \(2+1/3\), whereas at smaller valuation the
cube dominates the quadratic. The split alternative (3)
is excluded by the second case of §3, since
\(R^2=T^2-4w^2\) has valuation \(2/3\). For (2), write
\(T-w=r+b_1\theta+b_2\theta^2\), where \(b_2\) is a unit
and \(3\mid r,b_1\). The coefficient of \(\theta^2\) in
\(3aw(T-w)^2+a(T-w)^3\) vanishes. Its reduction modulo 27
is \(6aw r b_2\), so \(9\mid r\).
After multiplying (2) by the cube \(n\), the required cube is
\[
 \frac{na}{3}
     \frac{2w(T-w)+(T-w)^2}{b_1^2+b_1 b_2\theta+b_2^2\theta^2}.
\]
Divide numerator and denominator of the fraction by \(\theta^2\).
Modulo three the terms linear in \(b_1/\theta\) cancel in the
quotient, leaving \(2w/b_2+\theta^2\).
This unit is not scalar modulo three, excluding (2).

For \(d\ge3\) put \(T=w+3V,\ k=d-3,\ C'=C/27\).
Thus
\[
            H=3^{-k}\big(aV^2(V+w)+C'\big).                    \tag{6}
\]
If \(C'\) is a unit, the numerator has three simple roots
modulo three. Use §2 for \(k=0\), or the inverse series
for \(k\ge1\).
If \(0<v(C')<k\), the inverse series again exist. The root
near \(-w\) is simple and for the other two put
\(V=\sqrt{C'}\,Y\), then divide the equation by \(C'\).
The reduction \(awY^2+1=0\) has two distinct roots, and
\(3^k z/C'\) has positive valuation on the prescribed disc.

Next let \(k=0,\ v(C')>0\). There is one root of \(H=\theta\)
near \(-w\) and two of valuation \(1/6\). The former is the
only root possible in \(L\). Denote it by \(b\). For either
other root \(t\), formula (4) gives a difference from one
of valuation \(4/3\), so (2) together with its reciprocal
condition is impossible. Here \(K(t)/K\) is at most quadratic
and unramified. Indeed the quadratic discriminant has valuation
\(1/3\), which has even numerator in units of \(1/6\).
For (3) one needs to compare the
two nearby roots as follows.

### The close pair when \(v(C')\ge k\)

We treat all \(k\ge0\) at once, taking \(v(C')>0\) when
\(k=0\). Write \(s_0\) for the separated root near \(-w\).
It is in \(L\) locally by simple-root lifting. Write \(s_1,s_2\)
for the two others. Set
\[
          r=v(3^k\theta-C')\in\{k,k+1/3\}.
\]
Then \(v(s_1)=v(s_2)=r/2,\ v(s_1-s_2)=r/2\), and
\(v(s_1+s_2)\ge r\). Indeed in (6) divide \(V\) by
a square root of \((3^k\theta-C')/(aw)\); the two leading
terms have opposite signs. The last bound follows from
\(s_1+s_2=-w-s_0\).

We show that (3) is impossible. Assume all three roots belong
to \(K\). For \(k\ge1\) formula (4) for
\(M_{s_0}(s_i)/(s_i-s_0)^3\), \(i=1,2\), gives an element
differing from one by valuation at least \(1+k+1/3\), hence
a cube by simple lifting or the binomial series. Indeed
\(s_0\) is an integral series in \(3^k\theta\).
For \(k=0\) that ratio differs from one by valuation \(4/3\)
as above. Consider now (4) for \(b=s_2,\ t=s_1\).

* If \(r=k\) then \(k\ge1\). Divide the two close roots
  by \(\sqrt{C'}\). In the new coordinate their equation
  has two simple roots modulo the maximal ideal at
  \(\theta=0\), and the coefficient of \(\theta\) on its
  right is a unit. The coefficients of the inverse series
  are integral in \(\mathbb Q_3(J)\) if the roots belong to
  \(K\), after choosing the scaling as follows. One may replace
  \(\sqrt{C'}\) by any element of \(\mathbb Q_3(J)\) of valuation
  \(k/2\), for example \(J^k\), because the reduced roots then
  belong to \(\mathbb F_3\). Thus \(v(u)=k/2+1/3\) before
  scaling, and (4) differs from one by valuation \(4/3\).
  This excludes (3).
* If \(r=k+1/3\), let \(b=b_0+b_1\theta+b_2\theta^2\)
  as in (4). The leading term is \(b_2\theta^2\), by the
  value group. For \(k\ge1\) we have
  \[
        v(b_0)\ge r/2+1/3,\qquad
        v(b_1\theta)\ge r/2+2/3 .
  \]
  To check these sharper bounds, they are automatic if \(b\)
  belongs to \(L\), by the value group, since then \(k\) is odd.
  Otherwise conjugation over \(L\) interchanges the two close
  roots. Indeed it fixes \(s_0\). The real part has valuation
  at least \(r\), and the part in \(JL\) has the displayed
  gaps in its allowable valuations, with \(k\) even.
  For \(k\ge2\) this proves both bounds. For \(k=0\)
  the real part may have a term at valuation \(1/3\), so
  instead the expansion below needs a separate check.

  For \(k\ge1\), set \(d_0=t-b\).
  We have \(u/d_0=-1/2+O(\theta)\), and
  \(v(nb_1b_2/d_0^2)\ge2/3\).
  Completing the square in (4), the result is \(1/4\) up to
  an error of valuation at least \(5/3\), hence has cube class
  \(1/4\). This contradicts (3).

  For \(k=0\), put \(t=m_0+h,\ b=m_0-h\), with
  \(m_0=(-w-s_0)/2\in L,\ h\in JL\). In particular
  \(v(h)=1/6\). Use the real part for the quadratic extension
  \(K/L\). From (6),
  \[
        s_0=-w-\theta+O(\theta^2),\qquad
        m_0=\theta/2+O(\theta^2),\qquad
        h^2=-w\theta+O(\theta^2).
  \]
  Let \(R_b,R_0\) be the right sides of (4) evaluated at \(t\)
  for \(b,s_0\) respectively. We have
  \[
      4R_b=1+3\frac{(m_0-b_0)^2-n b_1b_2}{h^2}.
  \]
  Here \(v(b_0)\ge1/2,\ v(b_1)=0,\ v(b_2)=-1/2\).
  The real part of \(nb_1b_2\) has valuation at least one
  since \(nb_1b_2\in\mathbb Q_3(J)\) has valuation \(1/2\).
  Consequently up to errors of valuation **greater** than \(4/3\)
  the real parts are
  \[
        \operatorname{Re}(4R_b)=1-3\theta/(4w),\qquad
        \operatorname{Re}(R_0)=1-3\theta/w.
  \]
  Both ratios on the left differ from one in valuation at least
  \(7/6\) even without taking real parts. The leading real
  corrections agree to the stated precision. Therefore
  \(N_{K/L}(R_b/R_0)\) equals \(1/16\) up to terms of valuation
  greater than \(4/3\), hence has cube class \(1/16\) in \(L\)
  by the value group and binomial series. This is a noncube,
  contradicting (3) since the norm kills \(\omega\).

Thus (3) is impossible in every case. The two-equal alternative
(2) could remain only in (6) with \(v(C')\ge k\ge1\). Indeed
if the distinguished root were one of the two close roots in
\(L\), its complementary preimage at the other close root
would give the same noncube test. To make this last assertion
precise, the presence of one close root in \(L\) puts both
there, since \(s_0\in L\). The calculations above then exclude
the reciprocal cube condition at the other one. In particular
we have proved both necessary conditions at the start.

## 5. The auxiliary prime

Let \(p\) be as in the theorem. By dividing coordinates by a
power of \(p\) with integral exponent, we may assume
\(v_p(n)=e\in\{1,2\}\). This preserves all the hypotheses,
including the 3-integral value. Use the distinguished rational
cubic from (2). Translate and scale the parameter rationally
so that
\[
                 \beta=f\theta+g\theta^2,\qquad
                         \min(v_p(f),v_p(g))=0.
\]
Here valuations of zero are infinite. In the notation of
[the pure cubic cofactor calculation](pure_cubic_cofactor.md),
direct expansion gives
\[
\begin{aligned}
 M(T)&=T^3-3fgnT-n(f^3+ng^3),\\
 H(T)&=\frac{f^2T-gT^2+2fg^2n}{f^3-ng^3}+a M(T),\\
 \frac{3\theta^2H'(\beta)}{M'(\beta)}
     &=3a\theta^2+\frac{f^3+2ng^3-3f^2g\theta}{(f^3-ng^3)^2}.
\end{aligned}
\]
These formulas use only \(H(\beta)=\theta\).
The completion \(L_p=\mathbb Q_p(\theta)\) is totally ramified
of degree three. In particular cubes have **integer** valuation.

If \(p\mid f\) locally, multiply the last expression by the
cube \(n\). The fraction becomes a unit with residue
\(2/g^3\), and \(3a n\theta^2\) has nonintegral valuation
\(v_p(a)+5e/3\). A negative value contradicts the valuation
test and a positive one contradicts the residue test for
cubes. Thus \(f\) is a unit. Now the unscaled fraction is a
unit, so \(v_p(a)+2e/3>0\) by the valuation test. Either
\(v_p(a)\ge0\), or \(e=2,\ v_p(a)=-1\).

In the first case \(H\) is integral at \(p\) with a simple zero
at zero on reduction. In the second case \(H(pT)/p\) is integral
and its reduction is linear with nonzero slope. In either case
\(H\) has a rational \(p\)-adic root by simple-root lifting.
Thus all its roots lie in an extension of degree at most two.
This contradicts the [second local exclusion](Dec26RSResidualValuation.md),
finishing the proof.

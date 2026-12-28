# Changing the denominator on a quadratic cover

Fix integers $m,e$ with $3\nmid m$, $3\mid e$ and $e\ne0$.
Take a common rational polynomial $Q(t)=U+Vt+Wt^2$ and the algebra
$D^2=Q(t)$. Each coordinate of a triple is allowed the form
$a+u t+iD$ with independent rational coefficients. Require the cube sum
to be $3(m+t)$ identically. The two coefficients of the remainder
after reducing modulo $D^2-Q(t)$ must agree identically.

**Theorem.** Two such triples cannot take the values
$(x/e,y/e,z/e)$ and $(X,Y,Z)$ at $t=0$ with all six numerators
integers and at least one of $x,y,z$ prime to three. The two marks may
choose the two square roots of $U$ independently in $\mathbb Q$.
This includes $e=3$ and both hard classes of the original integer problem.

[The theorem in Lean](Dec28GRAffine.lean) is
`ThreeCubesResearch.GRConic.no_affine_transfer`. It depends on
[the derivative calculation](Dec28GRChart.lean) and
[the integer obstruction](Dec28GRConic.lean). All three files compile.
The printed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reducing the possible triples

Write $P_i(t)=a_i+u_i t$ and the three coordinates as $P_i+c_iD$.
First there is no affine solution depending on $t$ alone. The cubic
coefficient and Fermat's theorem at exponent three force the three
slopes to be $(u,-u,0)$ up to a cyclic permutation. The quadratic
coefficient gives $u^2(a_1+a_2)=0$, contradicting the linear coefficient.

The difference between the cube sum and the target is
$$
 (D^2-Q(t))\left(3\sum_i P_i c_i^2+D\sum_i c_i^3\right).
$$
If $\sum c_i^3\ne0$, vanishing of the second factor supplies an
impossible affine solution. Hence the vertical slopes are $(i,-i,0)$
up to a cyclic permutation, with $i\ne0$. The odd coefficient
then gives $P_1^2=P_2^2$. The sign must be positive since the other
sign gives $P_3(0)^3=3m$, impossible at three.

The resulting identity has the form
$$
 (S+At)^3+3(S+At)GQ(t)+4(Z+Bt)^3=12(m+t),\qquad G=4i^2.
$$
The analysis of this chart below also allows arbitrary rational $G$.

## The derivative

If $A\ne0$, put $w=Z-BS/A$ and evaluate at $-S/A$. This gives
$w^3=3(m-S/A)$. Both $T=3/(3m-w^3)$ and $Tw/3$ are integral
at three, since the valuation of $3m$ is one. Choose integers
$p,q,r$ with $T=p/q$, $Tw=3r/q$ and $3\nmid q$. Thus
$$
 pS=qA,\qquad pZ-3r=qB.
$$
When $A=0$ the cubic term forces $B=0$, and $(p,q,r)=(0,1,0)$ works.
The first derivative at zero, simplified with the constant term, gives
$$
 q S G V=2p S G U+4(q-3mp+3r Z^2).
$$
With the scaled marks $s=eS$, $z=eZ$, $d^2=e^2 G U$, we have
$$
  H=2p s d^2+4((q-3mp)e^3+3r z^2e),\qquad K=q s d^2,
  \qquad HU=KV.
$$
Thus $(H,K)$ measures the logarithmic derivative $V/U$, including
the branch case $U=0$ in the cross-multiplied relation.

## The integer step

The mark satisfies
$$
                  s^3+3sd^2+4z^3=12me^3.
$$
For the integral mark $e=1$ the equation modulo nine forces $3\mid sd^2$.
Write $(L,l)$ for its pair $(H,K)$. Then $3\nmid L$ and $3\mid l$.

At the other mark $3\mid e$ and the three entries $s,d,z$ are
primitive at three. Necessarily $3\nmid d$, since otherwise
$s^3+4z^3\equiv0\bmod9$ would force $3\mid s,z$. This rules out
$U=0$. It remains to preclude $LK=lH$. Write $l=3k$,
$J=Lq-6pk$, $P=Jd^2$, $C=q-3mp$. Both $J$ and $P$ are units
at three, and the putative equality says
$$
 Ps=3eB_0,\qquad B_0=4k(Ce^2+3r z^2).
$$
Eliminating $s$ gives
$$
 3e^3\big(4P^3(Jm-3kC)-9JB_0^3\big)
      =z^2\big(4JP^3 z+108krP^3e\big).
$$
More generally $3e^3 c=z^2(fz+3ge)$ with $c,f$ units at three
forces $3\mid z$ and then $3\mid e$. Divide both $z,e$ by three
and repeat. This contradicts $e\ne0$ by descent.

This obstruction applies to affine triples on the same quadratic
cover. Higher degree coordinates, other covers and isolated integer
points are outside the theorem. The general integer conjecture remains open.

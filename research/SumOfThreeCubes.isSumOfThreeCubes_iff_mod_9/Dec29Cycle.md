# Three coefficients of cyclic sums

In $R=\mathbb Z[\theta]/(\theta^3-n)$ write $W=(a,b,c)$ for
$a+b\theta+c\theta^2$ and use
$$
 W^\#=(a^2-nbc,\ nc^2-ab,\ b^2-ac).
$$
Subscripts $0,1,2$ refer to the three coefficients. For $X,Y,Z\in R$ set
$$
              F=X^\#Y+Y^\#Z+Z^\#X,\qquad G=X^\#Z+Z^\#Y+Y^\#X.
$$

**Test.** Use the following fixed congruences at three.

* The three constant coefficients are equal modulo three, as are the
  three linear coefficients.
* The quadratic coefficients sum to zero modulo three. If
  $3\nmid n$ or $9\mid n$, also require
  the three quadratic coefficients to be equal modulo three.

For any signed $n$ and any integer $d$ impose the three equations
$$
                        F_0=0,\qquad F_1=9d,\qquad G_2=0. \tag{1}
$$

The following are Lean theorems in the namespace
ThreeCubesResearch.CycleGrid.

1. Exact integral solutions of (1) subject to the fixed congruences
   give integer representations of $nd^3$ as a sum of three cubes.
   In particular $d=1$ gives the desired conclusion.
2. With $d=1$, existence modulo **every** positive integer is
   equivalent to $n$ avoiding $4,5\bmod9$. The fixed congruences at
   three always apply, even when the test modulus is prime to three.
3. If $3\parallel n$, the test for $d$ is equivalent to the existence
   of an integral point $(x,y,z,d)$ carrying the
   [simultaneous norm equations](Dec28EBSecant.md) at scalar 27.

See [exact recovery](Dec29CycleRecover.lean),
[the local theorem](Dec29CycleLocal.lean),
[the equivalence at valuation one](Dec29CycleCriterion.lean) and
[the lattice conditions](Dec29CycleTests.lean). Pass uses modulus
zero for ordinary equality. The theorem universal has the exact
signed conjecture as its conclusion **under the extra premise** that
solubility at every positive modulus implies Pass at zero. This
premise is open. Necessity of (1) for a given integer triple is
not asserted.

## Transform

Use $\omega^2+\omega+1=0$ and $\sigma\theta=\omega\theta$ with
$\sigma\omega=\omega$. Put
$$
  U=X+Y+Z,\qquad B=\sigma(X+\omega^2 Y+\omega Z),\qquad
  P=UB\bar B,\qquad NB=u+\omega v.
$$
Here $N$ is the cubic norm for $\theta^3=n$, and the bar fixes
$\theta$. The [three identities](Dec29CycleIdentities.lean) are
$$
       NU-u-v=9F_0,\qquad P_1=3F_1,\qquad P_2=3G_2 .
$$
Under the fixed congruences $3\mid U$. In the Eisenstein order
$3\mid B_0,B_1$ and $1+2\omega\mid B_2$. The additional congruences
amount to $3\mid B_2$. Hence $27\mid u,v$ by
[norm divisibility](Dec29CycleRegular.lean).
For (1) we have $P=-27z+27d\theta$ for an integer $z$. Indeed
$$
   P_0^3+n(27d)^3=NP=NU\,(u^2-uv+v^2)=u^3+v^3,
$$
so $27^3\mid P_0^3$ and $27\mid P_0$.
The triple is $(u/27,v/27,-P_0/27)$. The same calculation with
errors shows that (1) at modulus $27^3 m$ supplies a solution
of the cube equation modulo $m$. In particular $m=9$ gives
the necessary condition.

## Local construction

At valuation one use the [uniform local result](Dec28EBGrid.md)
at scalar 27. Taking integer representatives of the factors at
modulus $27m$ forces both norms to be divisible by 27. This gives
exactly the needed divisibilities of $U,B_0,B_1,B_2$ by the
ramification calculation in [Regular](Dec29CycleRegular.lean).
The [inverse transform](Dec29CycleLattice.lean) gives integral
$X,Y,Z$. The three identities above now give (1) modulo $m$.
At exact equality the argument gives the reverse implication in
part 3 as well.

At all other admissible levels one can start with scalar one and
multiply both factors by three. In fact [local_one](Dec29CycleOne.lean)
shows that scalar one works at every finite modulus exactly for
$n\bmod9$ in $\{0,1,2,7,8\}$. For the two unit cube classes at three
use a unit root $w^3=n$ modulo the prescribed power of three. Write
$w=s+3a$ with $s=\pm1$. The [formula](Dec29CycleSplit.lean)
$$
          N\big((s+a)+a\theta/w+a\theta^2/w^2\big)=s+3a
$$
gives the norm $w$ without dividing a coefficient by three. Use the
point $(w,0,0)$. For the other three classes take $x=\pm1,y=0$
and extract a unit cube root for $n-x^3$. The constructions at the
other primes come from the earlier local result.
[Integer representatives and scaling](Dec29CycleRows.lean)
then reduce the proof to the same transform.

# One determinant and the problem of making a rational scalar equal to one

The following results are checked in Lean. They concern signed integer levels. They leave open the existence of the required integer triple for every admissible level.

* For a noncube the three equations in the [bounded multiplier criterion](Dec27Tri.md) are a single determinant equation over the complex numbers.
* At levels divisible by 3 exactly once, no line of integral coefficients through a solution makes that determinant affine.
* A different choice of weights converts two homogeneous equations into a matrix of order three. On the normalized product locus the cube of this matrix is a rational scalar times the identity.
* For every nonzero admissible level one can make the scalar arbitrarily close to one, and move along an arithmetic progression to make it integral, keeping both of the first two factors fixed. The two properties are obtained **at potentially different points**.

## The two choices of weights

In $\mathbb Z[\theta]$ with $\theta^3=n$, set
$$
 P=ABC=p_0+p_1\theta+p_2\theta^2,\qquad
 E=NC+3ab(b\,NA+a\,NB)-6abp_0.
$$
Here the ring means the polynomial quotient, and $N$ is its cubic norm. Write $r^3=n$ with $r$ real and let $\omega=(-1+i\sqrt3)/2$. For any factor $A$ write $A_j=A(r\omega^j)$, and similarly for $B,C$. Define
$$
 H(c,u,v)=
 \begin{pmatrix}
 C_0 & a A_2 & a u B_1\\
 b v B_2 & C_1 & 3b A_0\\
 b A_1 & ca B_0 & C_2
 \end{pmatrix}.
$$
With $3c+u+v=6$ and $\eta=3c+u\omega+v\omega^2,\ \eta'=3c+v\omega+u\omega^2$,
$$
 \det H=E-ab(\eta r p_1+\eta' r^2p_2)+(cuv-3)a^2 b\,NB.
$$
This follows by expansion. Lean checks the two specializations below. [Images](Dec27CyImages.lean) · [Determinant](Dec27CyDet.lean)

Take $c=-1$ and $u,v=(9\pm\sqrt{93})/2$ in that order. Then $cuv=3$, $\eta=(-15+3i\sqrt{31})/2$ and $\eta'=\bar\eta$. Suppose $n$ is a noncube. An integer representation of $n$ by three cubes is equivalent to the existence of
$$
 1\le a,b\le 6|n|,\quad a\mid NA,\quad b\mid NB,\qquad
 \det H=(ab)^2\eta r.                                             \tag{1}
$$
Indeed the imaginary part forces $p_1+ab=r p_2$. Irrationality gives $p_2=0$ and $p_1=-ab$, leaving $E=0$. Conversely those equations give (1). [Weights](Dec27CyWeights.lean) · [Imaginary part](Dec27CyOne.lean) · [Equivalence](Dec27CyExact.lean)

For the second choice write
$$
 H(t)=H((2+t)/3,2+t\omega,2+t\omega^2)=H(0)+tK,\quad
 L=\det K=a^2b\,NB/3.
$$
If $L\ne0$, set $M=-K^{-1}H(0)$. Its characteristic polynomial is
$$
 \frac{\det H(t)}L=t^3-1+\frac{E-3ab r^2 p_2t}L.
$$
For $r\ne0$, we have $M^3=I$ exactly when $p_2=E=0$. For the reverse inference from the cube to the coefficients, Cayley–Hamilton gives a linear relation between $M$ and $I$. A scalar matrix with cube $I$ would have a nonzero quadratic coefficient in its characteristic polynomial. Thus the two coefficients in the correction term must vanish.

Consequently one can replace the determinant in (1) by $p_1=-ab$ and $M^3=I$. Here $B\ne0$ follows from $p_1=-ab$, and $NB\ne0$ because $n$ is a noncube. The same equivalence between the two homogeneous equations and the matrix cube holds at any nonzero integer scale $p_1=-abd$.

[Pencil](Dec27CyPencil.lean) · [Expansion](Dec27CySplit.lean) · [Cayley–Hamilton](Dec27CyChar.lean) · [Matrix cube](Dec27CyOrder.lean) · [Scale and equivalence](Dec27CyOrbit.lean)

## Approximating and clearing the scalar

Use $a=b=1$ and $ABC=S-\theta$ exactly, and write $x=NA$, $y=NB$, $q=xy$. Then
$$
 M^3=\lambda I,\qquad
 \lambda=1-\frac{3E}{y},\qquad
 E=3x+3y+NC-6S.                                                    \tag{2}
$$
Assume $n\ne0$, $n\bmod 9\notin\{4,5\}$, and take a nonzero integer $m$. For any open interval $(u,v)$ there are such rows with arbitrarily large $|S|$ and
$$
  (3mn,q)=1,\qquad 3mn\mid E,\qquad \lambda\in(u,v).
$$
Indeed the [unscaled approximation](Dec27Unscaled.md) lets us place $(x/S,y/S,NC/S)$ arbitrarily close to any $(X,Y,Z)$ with $XYZ=1$. Taking $Y=-1$ yields the limiting scalar $9X-26-3/X$, which attains all real values as $X$ ranges over the positives. [Scalar identity](Dec27CyScalar.lean) · [Density](Dec27CyDense.lean)

Fix one such row. For $t\in\mathbb Z$ keep $A,B$ and substitute
$$
 C_t=C+mt(AB)^\#,\qquad S_t=S+qmt,
$$
where $\#$ denotes the norm adjugate. We still have $AB C_t=S_t-\theta$. The new error is
$$
 E_t=E+mt(3S^2+q(3Smt+qm^2t^2-6)).
$$
For **every** $k\ge0$ and $v_0\in\mathbb Z$, the integers $t$ such that $E_t\equiv v_0\bmod q^k$ form exactly one residue class modulo $q^k$. The difference $E_t-E_{t'}$ is $(t-t')$ times an integer congruent to $3mS^2$ modulo $q$. This is a unit there because $S^3-n=q\,NC$. The same unit gives the lifting step for every power, without a squarefreeness assumption on $q$.

Taking target zero gives $mq^k\mid E_t$ on a full progression, since $m\mid E_t$ always. In particular for $k\ge1$ both $1-3E_t/y$ and $1-3E_t/x$ are integers. If the same $t$ has $|3E_t|<|y|$, we obtain $E_t=0$ and hence a solution by
$$
 (S_t-x)^3+(S_t-y)^3+(x+y-S_t)^3=n+qE_t.
$$
We can arrange the strict inequality at the initial point using $(u,v)=(0,2)$. A nonzero shift changes $S$ by at least $|mq|$, so the initial inequality does not furnish one on the cancelling progression.

[Lifting](Dec27CyLift.lean) · [Moving factor](Dec27CyMove.lean) · [Residue class](Dec27CySelect.lean) · [Both statements](Dec27CyBoth.lean) · [Integer scalar and exact test](Dec27CyIntegral.lean)

## Why a linear determinant does not suffice

Return to (1) and suppose $3\mid n$ and $9\nmid n$. Write $H=H(A,B,C)$ with the first choice of weights. If
$$
 \det(H+tH(U,V,W))=\det H+tD\quad\text{for all complex }t
$$
at a solution of (1), with $U,V,W$ integral order elements, then $U=V=W=0$.

Here is a proof, including the more general base point hypothesis used in Lean. Let $k=3ab^2$, $l=3a^2b$, $h=1$, $e=3ab$, so $e^3=3klh$. Suppose
$$
 (k\,NA,l\,NB,h\,NC)=d(x,y,z),\qquad d\ne0,\qquad 3\nmid xyz.
$$
At a solution this holds with $d=3(ab)^2$ and $S=p_0/(ab)$ integral by the bounded multiplier criterion. We have $S^3-n=3xyz$, so $3\mid S$ and $3\nmid xyz$.

Set $X=k\,NU$, $Y=l\,NV$, $Z=h\,NW$. The cubic term in the determinant vanishes. As in (1), taking imaginary parts forces $UVW$ to be rational. Thus with $s=e\,UVW$ we have
$$
 s^3=3XYZ,\qquad X+Y+Z=2s.
$$
The three cubes of $s-X,s-Y,s-Z$ sum to zero. Fermat's theorem for exponent three forces their sum to be zero, so $s=0$ and at least one direction vanishes. Relabel to take $W=0$, $X+Y=0$.

By the quadratic term $T=e\,UVC$ is rational. Write $J=k A U^\#$, $R=l B V^\#$ and use the subscript $[0]$ for the constant coefficient in the order. Then
$$
 T^3=-3X^2dz,\qquad 2T=3J_{[0]}+3R_{[0]},\qquad
 3z\,NJ=-xT^3,\qquad 3z\,NR=-yT^3.
$$
For every order element $F$, the divisibility $(3^i)^3\mid 3NF$ implies $3^i\mid F_{[0]}$. For $i=1$ use the norm modulo three. For $i\ge2$, $27\mid NF$ forces first the constant coefficient, then the linear and quadratic coefficients to vanish modulo three by the norm formula and $3\parallel n$. Divide $F$ by three and repeat. Consequently $3^i\mid T$ implies $3^i\mid J_{[0]},R_{[0]}$, whence $3^{i+1}\mid T$. This proves $T=0$, giving $X=Y=0$ and $U=V=0$.

[Determinant differences](Dec27CyDiff.lean) · [Reading coefficients](Dec27CyRead.lean) · [Quadratic term](Dec27CyCombine.lean) · [Fermat](Dec27CyFermat.lean) · [Norm at three](Dec27CyDepth.lean) · [Divisibility](Dec27CyPolar.lean) · [Two directions](Dec27CyTwo.lean) · [General base point](Dec27CyRigid.lean) · [Application at a solution](Dec27CyNoLine.lean)

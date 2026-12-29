# A linear parameter in the characteristic polynomial

Let $E=\mathbb Z[\omega]$, $\omega^2+\omega+1=0$, $J=1+2\omega$. For
$w=s+\omega h$ use $Q(w)=s^2-sh+h^2$, $\operatorname{Tr}w=2s-h$,
$\delta w=h-s$ and $\operatorname{im}w=h$. All formulas use this
integral basis.

## Sufficient test at any signed level

Choose $a,b,c\in E$ and write
$$
 q=ab=t+\omega(m+t),\qquad G=ac\bar b=g+\omega h,\qquad
 K=c^2\bar b-b^2\bar a.
$$
Thus $m=\delta q$. Require $m\ne0$ and
$$
 Q(c)=-\operatorname{Tr}q=m-t. \tag{1}
$$
Find $L\in\mathbb Z$ from the single linear equation
$$
 (Q(a)+\operatorname{Tr}(bc)) L=\delta K-\operatorname{im}(a^2c).
 \tag{2}
$$
Finally test
$$
 L^3+3tL+2g-h=nm^3,\qquad
 m^2\mid W,\qquad
 W=\frac{(1-\omega)Lbc+K}{J}. \tag{3}
$$
Then $n=x^3+y^3+z^3$, where
$$
 x+\omega y=W/m^2,\qquad z=(tL+g)/m^2 .
$$
In particular $m=1$ removes the divisibility test. Given $m,c$,
the single element $q$ is fixed and there are only finitely many
factorizations $ab=q$. The existence of suitable data for every
admissible $n$ is open.

### Proof in Lean

[Coordinates](Dec29OrbitCoordinates.lean) gives $Q(G)=m^3-t^3$.
By [Grid](Dec29OrbitGrid.lean) the quotient $W$ is always integral
under (1), even if $3\mid m$. An explicit formula is
$$
 W=\omega^2 Lbc+c\operatorname{im}(c\bar b)+
 b(t+\omega\operatorname{Tr}q)-b\operatorname{im}(b)\bar a .
$$
Put $S=LQ(a)+\operatorname{im}(a^2c)$ and $Z=tL+g$. The main identity
before (2) is
$$
 Z^3+S Q(W)=m^3(L^3+3tL+2g-h).
$$
One way to verify it uses $T=(1-\omega)Lq+G$. We have
$$
 Q(b)S=Q(q)L+\operatorname{im}(qG),\qquad
 3Q(a)Q(W)=(m-t)Q(T)+Q(q)^2-\operatorname{Tr}(T\bar qG).
$$
Multiplying and using the [scalar factorization](Dec29OrbitFactor.lean)
proves the identity after cancelling $3Q(q)$. Equation (2) is precisely
$S=\delta(JW)$, the sum of the coordinates of $W$. Hence $S Q(W)$
is their cube sum. Under (3), $m^6\mid Z^3$ forces $m^2\mid Z$.
[Point](Dec29OrbitPoint.lean) proves reconstruction and the conclusion
in the signed three-cubes definition.

## Relation to the cyclic test

Here is a paper derivation explaining the parameters. Start with a
[cyclic lift](Dec29Cycle.md) at $d=1$ and $3\parallel n$. Use its
[matrix](Dec29CycleMatrix.md) $M$ with rows $X,Y,Z$ and write
$\Delta=\det M=-3m$, so $m\equiv1\bmod3$. Let $P$ carry a column
$(u,v,w)^t$ to $(v,w,u)^t$. Put
$$
 A=\begin{pmatrix}0&1&0\\0&0&1\\ n&0&0\end{pmatrix},\qquad
 B=MAM^{-1}.
$$
The [pencil identity](Dec29CyclePencil.lean) gives
$$
 \det(B+sP)=n+s^3-3s/m,\qquad
 \operatorname{tr}(P^2B)=0,\quad \operatorname{tr}(PB^2)=-3/m .
$$
Use
$$
 H=\begin{pmatrix}1&1&1\\1&\omega&\omega^2\\1&\omega^2&\omega\end{pmatrix},
 \quad D=H^{-1}PH=\operatorname{diag}(1,\omega,\omega^2),
 \quad U=mH^{-1}BH.
$$
The entries of $U$ lie in $E$. Only the prime three needs attention.
Write $M=[3r\ s\ w]$ with column vectors $r,s,w$. The matrix
$[r\ s\ w]$ is invertible at three and
$Br=(n/3)w$, $Bs=3r$, $Bw=s$. Thus $B$ is integral at three.
Modulo three, $s$ is a nonzero constant column, and the sums of
entries of $s,w$ vanish. Consequently all row and column sums of
$B$ vanish modulo three. Expand $\bar H^t B H$ around the matrix
of ones on both sides. The constant and linear terms are divisible
by three at this prime, and the quadratic term by $J^2=-3$.
This proves the claim since $H^{-1}=\bar H^t/3$.

Conjugation interchanges the last two indices. The trace conditions
$\operatorname{tr}U=\operatorname{tr}(D^2U)=0$ force
$$
 U=\begin{pmatrix}
 L&a&\bar a\\ b&\omega^2L&c\\ \bar b&\bar c&\omega L
 \end{pmatrix}.
$$
From $\operatorname{tr}(U^2)=0$ and $\operatorname{tr}(DU^2)=-3m$
we get (1) and $\delta(ab)=m$. Expansion gives
$\det U=L^3+3tL+2g-h=nm^3$.

To see (2) and the divisibility in (3), put $M'=H^{-1}M$ and
let $v=(u,v_1,v_2)$ be a row of indeterminates. Then
$$
 \det\begin{pmatrix}v\\vU\\vU^2\end{pmatrix}
     = Jm^2 N(vM')
$$
where $N$ denotes the cubic norm in the basis $1,\theta,\theta^2$,
$\theta^3=n$. Indeed $UM'=mM'A$ and $\det M'=m/J$.
On the left the coefficients of $u^3,v_1^3,uv_1v_2$ respectively are
$$
 JS,\qquad JW,\qquad 3J(L^3+tL-h).
$$
Here (1) has been used in the last coefficient. Write the output of
the cyclic test as $(x,y,z)$. In $N(vM')$ the first two coefficients
are $x+y$ and $x+\omega y$ by the norm equations. For the mixed
coefficient, form the matrix of evaluations
$M'\operatorname{diag}(1,\theta,\theta^2)H$. The even permutation
products sum to $-3z$ since they are the three conjugates of
$\theta-z$ by the cyclic product equation. The determinant is $-3mn$.
Thus the sum of all six permutation products is $3(mn-2z)$.
Comparing gives
$$
 S=m^2(x+y),\quad W=m^2(x+\omega y),\quad
 L^3+tL-h=m^2(mn-2z).
$$
This proves (2), (3) and $Z=m^2z$. This direction starts with the
additional lift. No such lift for all triples is assumed.

## When the linear equation vanishes

For any integer $j$ take
$$
\begin{aligned}
 a&=3j^2-j-1+(j-1)\omega,\\
 b&=-3j^2-2j-1+(-3j^2-j-1)\omega,\\
 c&=-3j^2-j+1+(-3j^2+j)\omega.
\end{aligned}
$$
Then $m=1$ and both sides of (2) vanish for every $L$. Substituting
$L=k+3j^2$ gives $n=k^3+(3jk+2)(3jk+1)$.
[Free](Dec29OrbitFree.lean) verifies this family. More generally
write $n=k^3+eH(H-e)$, $k\ne0$. The single divisibility
$$
                        9k^3\mid H(H-2e)^3
$$
suffices, since it implies $3k^2\mid H(H-2e)^2$. With the respective
quotients $p,q'$ the three entries are $e+p,k-q',H-e-p$.

There is a sharp restriction on this generalization. If $n$ is cube-free,
$k^3\mid n(H-2e)^3$ forces $k\mid H-2e$. Put $H-2e=kv$. Now $9\mid Hv^3$.
If $n$ is outside the cubes modulo nine, then $9\nmid H$, hence $v=3j$
for some integer $j$. Conversely this suffices. For those levels the
generalization is therefore equivalent to the existence of $j,k,e$
with $k\ne0$ and
$$
                  n=k^3+2e^3+9jke(jk+e).
$$
See [Integral](Dec29OrbitIntegral.lean) and
[Binary](Dec29OrbitBinary.lean). This binary formula misses all levels
divisible by nine but not 27, since $9\mid k^3+2e^3$ forces both
variables to be divisible by three.

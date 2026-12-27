# A forced denominator over the generic disc T = 3U

For any $A,B,C,D\in\mathbb Z[U]$ with
$$
 A^3+B^3=C^3+3U D^3
$$
every coefficient of $D$ is divisible by three. This is [Gauss.denominator](Dec27CRGauss.lean), checked in Lean including the passage modulo nine. The proof does not assume any coordinate is a polynomial after division by $D$.

Equivalently, in every rational section $x^3+y^3+z^3=3U$ over $\mathbb Q(U)$ at least one coordinate has negative 3-adic Gauss valuation. To see this, clear the denominators and divide out their common coefficient content. If $3\mid D$, one numerator has a coefficient prime to three. Its Gauss valuation after division by $D$ is negative. In fact exactly two numerators are nonzero modulo three, as the reductions below show. The conclusion concerns the generic variable $U$. It allows cancellation at individual values.

## Reduction

Write $a,b,c,d$ for the reductions in $\mathbb F_3[U]$. First $(a+b-c)^3=0$, so $A+B=C+3R$ for an integral polynomial $R$. Expanding the cube and cancelling three gives
$$
 AB(A+B)+U D^3=3R(C^2+3CR+3R^2).
$$
Thus $ab(a+b)+Ud^3=0$. When $d=0$, this gives $abc=0$ and $a+b=c$. Unless all three vanish, exactly two survive.

Suppose $d\ne0$ and put $r=a-b$. The last equation becomes
$$
 b^3-r^2 b=U d^3.
$$
Take a solution of least $\deg d$. Differentiation gives $-r(2r'b+rb')=d^3$. If $r$ is nonconstant then any irreducible factor of $r$ divides $d$, hence also $b$. Dividing all three of $b,r,d$ by this factor contradicts minimality. If $r$ is constant, including zero, the left side has degree at most zero for constant $b$ and exactly $3\deg b$ otherwise. Neither equals $1+3\deg d$.

## A separate square test

The same file verifies an independent shorter obstruction when $d\mid c$, which includes a polynomial coordinate with 3-integral coefficients. Write $c=dp$. Then $p\ne0$ and $(p(a-b))^2=p(p^3+U)d^2$. The rational square root of $p(p^3+U)$ is a polynomial $s$. With $f=p^3+U$ one gets $2ss'=p'f+p$ since $f'=1$. Squaring shows $f\mid p^2$. This contradicts $\deg f=\max(3\deg p,1)>2\deg p$.

# A uniform positive common denominator of order five thirds

**For every positive integer $n$, there exist $x,y,z,d\in\mathbb Z_{>0}$ such that**

$$
x^3+y^3+z^3=nd^3,\qquad d^3\le 10^{75}n^5.
$$

The same $d$ clears all three coordinates. The least common denominator of the rational triple $(x/d,y/d,z/d)$ divides $d$. The construction uses integer arithmetic and one floor cube root. Its single-coordinate and pair-sum formulas also show that the third coordinate, the sum of the other two coordinates, and the sum of all three coordinates have reduced denominators $O(n^{4/3})$.

The theorem follows by specializing the two-parameter family in §7 of Richmond's paper near the slope $3/2$. Mordell's published extract attributes an $O(n^2)$ denominator estimate to Davenport and Landau. The extract and bibliographic sources inspected do not establish what the strongest subsequent estimate is. No priority claim is needed for the following direct proof. [Richmond, §§6–7](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/83C2B18408E842400B434976CE827B32/S0013091500007604a.pdf/on_rational_solutions_of_x3_y3_z3_r.pdf#page=8) [Mordell, published extract](https://www.cambridge.org/core/journals/mathematika/article/abs/on-the-representation-of-positive-integers-as-sums-of-three-cubes-of-positive-rational-numbers/9AD8DCD4CA53BFD65210870D4A82143E) [Davenport and Landau, original publication](https://link.springer.com/chapter/10.1007/978-1-4615-4819-5_4)

## The integer construction

Put $m=1000^3 n$, $r=\lfloor\sqrt[3]{m}\rfloor$, $g=2r$, $a=3r-12$ and $c=3g-2a=24$. Define

$$
\begin{aligned}
b&=3m-6g^3+6ag^2-a^3,\qquad H=b^2+9mc^2g,\qquad D=3acH,\\
U&=9amc^2(b+3cg^2),\qquad W=9ma^3c^3,\qquad V=27mc^3g^3-b^3 .
\end{aligned}
$$

The output is $(x,y,z)=(U-V,V+W-U,U-W)$ with common denominator $d=1000D$. The polynomial identity $x^3+y^3+z^3=mD^3$ holds for arbitrary $m,g,a$, provided $c,b$ have the definitions above. For comparison with Richmond's final display, his parameter $p$ is $a/g$, his $S$ is $9m/g^3$, and his $s$ is $b/(cg^2)$. The affine quantities $U/D,V/D,W/D$ represent the total, the last pair sum and the first pair sum, respectively, at level $m$.

The power saving arises because $g$ is within two of $2m^{1/3}$ while $c$ stays fixed. Indeed
$$
b=3(m-r^3)+36r^2-1296r+1728 .
$$
Since $r\ge1000$ and $r^3\le m<(r+1)^3$, one has $0<b\le48r^2$ and $m\le2r^3$. Therefore $H\le23040r^4$ and $D\le5000000r^5$. Cubing $1000D$ and using $r^{15}\le m^5$ proves the stated bound. Furthermore $U,W$ are both divisible by $3ac$. Thus $U/d,W/d$ and $z/d$ all have denominators dividing $1000H=O(n^{4/3})$.

To check positivity, set $p=a/g$ and use $7/5\le p\le3/2$, $0<b\le cg^2/2$ and $g^3\le9m$. The identity
$$
U-V=27mc^3g^2(a-g)+9amc^2b+b^3
$$
is positive. The sign of $U-W$ follows from $a^2<3g^2$. Finally
$$
V+W-U=9mc^2(3cg^3-ab-3acg^2+a^3c)-b^3 .
$$
The bracket exceeds $cg^3/3$ because $3-3/4-9/2+(7/5)^3>1/3$. Using $b^3\le c^3g^6/8$ and $9m\ge g^3$ yields positivity. These inequalities have absolute margins, so all three rational coordinates lie between fixed positive multiples of $n^{1/3}$.

The entire integer theorem, including the rounded choice and the explicit denominator bound, is proved in [PositiveRoundedRichmond.lean](PositiveRoundedRichmond.lean) as `ThreeCubesResearch.PositiveRoundedRichmond.positive_bounded_common_denominator`. Its kernel axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`. The assertions about the three smaller individual denominators and the uniform margins follow from the displayed formulas.

## The factor three in this parametrization

For $n\equiv\pm3\pmod9$, the whole rational chart above has a pole at three in the pair sum $y+z$. To see this, express its rational inputs in primitive homogeneous coordinates as $a/t,g/t$, with $a,g,t\in\mathbb Z_3$ and at least one a unit. Then $m=t^3n$, and $y+z=V/(tD)$ by homogeneity. If the denominator is nonzero there are three cases.

* When $a$ is a unit, $c,b,H,V$ are all units modulo $3$ and $3\mid D$.
* When $a$ is divisible by three and $g$ is a unit, $v_3(b)=1$ because $-6g^3$ is the unique term of that valuation. Then $v_3(H)=2$, $v_3(V)=3$ and $v_3(D)\ge5$.
* When both $a,g$ are divisible by three, $t$ is a unit and $v_3(m)=1$. The term $3m$ gives $v_3(b)=2$. Therefore $v_3(H)=4$, $v_3(V)=6$, and $v_3(D)\ge7$.

In each case $v_3(V)<v_3(tD)$. The primitive integer clearing obstruction is kernel-checked as `pair_sum_pole` in [RoundedRichmondAtThree.lean](RoundedRichmondAtThree.lean), with only the three standard axioms. The same valuation comparison gives the stated local conclusion. This proof pertains to the image of this rational parametrization on its domain of definition. It does not preclude an integral point on the original surface.

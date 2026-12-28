# A compulsory scalar variation raises the degree bound to 33

Keep the hypotheses and notation of
[the shifted specialization argument](Dec28GRArtin.md).
Suppose a rational polynomial triple with
$x^3+y^3+z^3=T$ takes 3-integral values at $T_0=3u$,
where $u$ is a 3-adic unit. Then

* the degree of the triple is at least 33,
* some ordinary coefficient has 3-adic valuation at most $-50$,
* if the degree is below 54, the first integral radius has
  $h=p/27$ with $p\equiv5\bmod9$.

The argument for these statements is on paper.
[Dec28GRScalar.lean](Dec28GRScalar.lean) proves the residue algebra
including the nonvanishing of the scalar, in
`ThreeCubesResearch.GRArtin`. The printed axioms are propext,
Classical.choice and Quot.sound.

## Terms through weight four ninths

Write $T=T_0(1+3^h U)$, where $h=p/q>1/2$ is minimal for the
three polynomials to be integral in Gauss valuation.
The previous argument shows $27\mid q$ and gives a coefficient
of $a=(x-y)/2$ of index $j\ge q$ and weight zero. If $q>27$,
then $j\ge54$, so the assertions follow immediately. Suppose
$q=27$. Use the same $s=x+y$, $S=x+y+z$. Recall
$$
 s a^2-s^3/4+s^2 S-s S^2+S^3/3=u(1+3^h U).                     \tag{1}
$$

Set $b=3^{1/9}$. In all three polynomials, the coefficients
at exponents not divisible by three have valuation strictly greater
than $1/2$, by the pair norm argument. All other valuations belong
to $\frac19\mathbb Z$. We can therefore work in characteristic
three through weight $4/9$, writing
$$
 \begin{aligned}
 s&=P+b s_1+b^2 s_2+b^3 s_3+b^4 s_4,\\
 a&=A+b a_1+b^2 a_2+b^3 a_3+b^4 a_4,\\
 S&=b^3 H+b^4 J .
 \end{aligned}
$$
The coefficients here are polynomials in $\mathbb F_3[U]$.
For each index $i$ the corresponding rational Taylor coefficient
is scaled by $3^{i(1+h)}$ times a unit. Thus there is at most one
digit below weight one at each index, and ordinary carries enter
only at weight one or higher. For the divided cube $S^3/3$,
omitted terms of weight $>1/2$ have pure cubes of weight $>1/2$
after division. Mixed terms have no denominator and weight at least one.
The contribution is exactly $H^3+b^3 J^3$ in this truncation.

We have $P(0)=c=-\bar u\ne0$, $A(0)=0$, $A$ nonconstant,
$(A,P)=1$ and
$$
                    A^2 P=(P-c-H)^3.                             \tag{2}
$$
In particular $A\nmid H$ by the
[Artin–Schreier obstruction](Dec28GRArtin.lean).

## Two common corrections

The coefficient of $b$ in (1) gives $A^2 s_1-AP a_1=0$, so
$$
                   s_1=P L,\qquad a_1=A L
$$
for some polynomial $L$. At $b^2$ the contributions quadratic in
the preceding correction add to $3A^2 P L^2=0$. Hence
$s_2=P B$, $a_2=A B$ as well. These are the lemmas
`scalar` and `next_scalar`.

Reduce the equations at $b^3,b^4$ modulo $A$. Every relevant term
of $sa^2$ contains a factor $A$, since $a_1,a_2$ are multiples
of $A$. Thus the equations are
$$
      P^2 H-P^3 L^3+J^3\equiv0,\qquad
      P^2 J-P^2 L H\equiv0\pmod A .
$$
Since $P$ is coprime to $A$, we have $J\equiv LH\bmod A$.
Substitute in the first congruence and use (2) to deduce
$$
                     P^2 H\equiv c^3 L^3\pmod A .                  \tag{3}
$$
In particular **$L\ne0$**, or else $A\mid H$. These are the
lemmas `cubic_condition` and `nonzero_scalar`.

## Order and degree

All exponents of $A,P$ are divisible by 27. If $\deg A\ge54$
there is nothing further to prove. Otherwise $A=m U^{27}$,
$m\ne0$. The order at zero of $A^2P$ is 54 and that of
$(P-c)^3$ is at least 81. Hence (2) forces $H$ to have order 18.
Equation (3) then forces $L$ to have order six.
In particular $s_1$ starts at $U^6$, so $6h\equiv1/9\bmod1$,
equivalently $p\equiv5\bmod9$.

Now $a_1=A L$ has a nonzero coefficient of index 33. The
unscaled Taylor coefficient of that index around $T_0$ has valuation
$$
                    1/9-33(1+h)\le1/9-33(1+14/27)=-50.
$$
The center is integral at three, so some ordinary coefficient
has at most that valuation. The same conclusion passes from $a$
to at least one of $x,y$. This proves the two numerical bounds.

The congruences leave actual residue solutions. For example
$A=U^{27}$, $P=c=1$, $H=-U^{18}$, $L=-U^6$ and $J=U^{24}$
meet (2) and both congruences. Thus the argument gives a lower
bound on the degree of a proposed formula at a hard specialization.
It does not rule out all such formulas or decide the integer problem.

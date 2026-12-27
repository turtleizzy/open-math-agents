# Transferring a split residual to the two-cube equation

The [Lean equivalence](Dec27Transfer.lean) concerns the following
[congruence condition](Dec27TransferAll.lean). Fix $n\ne0$ away from $4,5\bmod 9$. Put $b=\sigma n$
with $\sigma=\pm1$ chosen so $b\bmod9\in\{0,3,7,8\}$.
Let $M$ be any positive modulus and $P$ any bound. There is a fixed $d>0$ and there are arbitrarily large $Y$ with
$$
  F=Y^3-b=d\,N(C),\qquad C=X+\omega Z,\qquad X+Z\equiv d\pmod M ,
  \qquad p\mid F\Longrightarrow p>P,\ p\equiv1\bmod3.           \tag{1}
$$
Here $\omega^2+\omega+1=0$, $N(C)=X^2-XZ+Z^2$ and $f(C)=(X+Z)N(C)=X^3+Z^3$.
An equality $X+Z=d$ would give $(\sigma Y,-\sigma X,-\sigma Z)$.
More precisely, [the exact error](Dec27Transfer.lean) is
\[
 n-\big((\sigma Y)^3+(-\sigma X)^3+(-\sigma Z)^3\big)
       =\sigma(X+Z-d)N(C).
\]
It is divisible by $M N(C)$. An absolute bound $|X+Z-d|<M$ would suffice.
This bound remains open. In particular, $d$ and the triple may change with
$M$. No passage to the limit is justified.

Conversely the congruence condition forces admissibility by taking $M=9$.
At zero, (1) holds with $\sigma=d=1$, $Y=q^2$, $X=q^3$, $Z=0$ and
an arbitrarily large prime $q\equiv1\bmod 3M$.
The equivalence has the same right side as the conjecture. Its left side
allows a congruence in place of the exact coefficient sum and imposes
the additional support and unboundedness conditions in (1).

The proof combines [a split specialization](Dec27CRFull.lean),
[a finite set of corrections](Dec27TransferSupply.lean),
[local existence](Dec27TransferLocal.lean), [transfer](Dec27TransferMark.lean)
and [the fixed cofactor argument](Dec27TransferFixed.lean).
The Lean namespace is `ThreeCubesResearch.ResidualTransfer`.

## A finite set of corrections

Enlarge $M$ to include $2,27,7$ and all primes of $b$. Enlarge $P$ to
exceed all primes of $M$. Call a positive integer good if all primes
dividing it are larger than $P$, are one modulo three, and admit a cube
root of $b$. Write $\mathcal H$ for the residues modulo $M$ of Eisenstein
integers with good norm. This is a finite group. It contains $1$, is
closed under multiplication, and the inverse modulo $M$ is a positive
power since the norm is prime to $M$. Choose an integral representative
with good norm for each class. Let $D$ be the product of these norms.

The [specialization theorem](Dec27TransferInput.lean) gives the following input.
We can choose arbitrarily large $Y$, with $F>0$ good and $D\mid F$, with

* $F\not\equiv0,3,4\bmod7$,
* $F\equiv1\bmod9$ when $b\equiv7,8\bmod9$,
  $F\equiv7\bmod9$ when $b\equiv3\bmod9$, and
  $F\equiv1\bmod27$ when $9\mid b$,
* $Y$ a nonzero cube modulo each prime $p\equiv1\bmod3$ dividing $b$.

Choose $C_0$ of norm $F/D$, possible by splitting of all its primes.
We show below that some $h\in\mathcal H$ has $f(h)\equiv F\bmod M$.
Use the selected representative $U$ of $h/C_0$. Now $C=C_0 U$ and
$d=D/N(U)$ give (1) by cancelling $N(C)$ modulo $M$.
There are only finitely many possible $d$, so one works for unbounded
$Y$. Multiplying the initial $D$ by any good integer before choosing
$Y$ lets us require that integer as a factor of $d$.

## A source of local factors

Every unit residue modulo $M$ of the form
$$
               (A^3-b B^3)/g,\quad A,B\in\mathbb Z[\omega],
               \qquad g=1\text{ or }3,                             \tag{2}
$$
with integral quotient belongs to $\mathcal H$. Enlarge the modulus
of the inputs by $g$ to accommodate the division. At any additional
small prime take $A=1,B=0$ by the Chinese remainder theorem.

Fix a nonzero lift of $B$. Write $A=x+y\omega$, and $y_i$ for the
second coefficient of $\omega^i B$, $i=0,1,2$. Choose $y$ in its
prescribed progression with $y^3-b y_i^3\ne0$ for every $i$.
Avoid all primes outside the prescription that divide
$$
               N(B)\prod_{i=0}^2(y^3-b y_i^3)
$$
by varying $x$ in its progression. This is possible since
$N(A^3-b B^3)$ is monic of degree six in $x$, the primes in question
are greater than six, and only finitely many remain. At an inert prime
$q$ dividing the resulting norm, reduction gives $A^3=b B^3$ in
$\mathbb F_{q^2}$. Cubing is bijective in $\mathbb F_q$, so $A$ is
a scalar cube root of $b$ times $\omega^i B$, contradicting avoidance
of the displayed integer. At a split prime one component gives a cube
root of $b$ since $B$ is a unit. This proves the [lifting assertion](Dec27TransferLift.lean).

## Solving the finite problem

The choice in (2) is independent at each prime power of $M$, by CRT on
the two coefficients of each input, allowing one extra digit at three
when $g=3$. When $b\equiv3\bmod9$, write $b=3m$, and form a product
$\delta$ of three factors (2) with $g=3$. At three take
$A=1+2\omega,0,0$ respectively, with $B=1$ each time. Thus
$\delta=(-1-2\omega-m)m^2\equiv1+\omega\bmod3$, and $f(\delta)\equiv2\bmod9$.
At all other places take $A=3,1,1$ and $B=0$ each time so the product
is one. In the other classes put $\delta=1$.

Use two further factors (2) with $g=1$ and a scalar cube $t^3$ to
multiply $\delta$. At three we want the product of the two further
factors to be a scalar $c$ with $c^3 f(\delta)\equiv F\bmod27$.
For $9\mid b$ use $c=1$. Otherwise $F/f(\delta)\equiv\pm1\bmod9$
so it suffices to realize all scalar units $c$ modulo nine. For
$b\equiv3$ the values $a^3-b e^3$ with $a,e=0,\pm1$ already cover them.
For $b\equiv7,8$ they include $\pm1,\pm2$, so products give all six.
At this place one can now scale $f$ by $t^9$ to match $F$ to arbitrary
precision, since all units congruent to one modulo 27 are ninth powers.

At $p\ne3$ it suffices to match $F$ modulo $p$, since the final scalar
$t^9$ can again supply all higher digits. For $p\equiv2\bmod3$, every
unit is a ninth power. At split primes dividing $b$, the choice of $Y$
makes $F$ a ninth power modulo $p$. Take both further factors one.

At remaining split primes the ring modulo $p$ is a product of two
copies of $\mathbb F_p$. In each component the products of two
values $a^3-b e^3$ cover all nonzero elements. In fact if $b$ is
a noncube, those values include the cubes and a noncube together with
its multiples by cubes. If $b$ is a cube they include sums of two cubes.
Some such sum is a noncube, since the cubes would otherwise be closed
under addition and contain the whole prime field. This proves the claim
since the nonzero cubes have index three. We can thus choose any
$h=X+\omega Z$ with $X^3+Z^3=F$ modulo $p$. Such a pair exists by
[the two-cube lemma](Dec26MAHallSum.lean) for $p>7$, and by the
choice of $F$ for $p=7$. The [split-prime proof](Dec27CRField.lean), [ramified calculation](Dec27TransferThree.lean) and [ninth-power lift](Dec27TransferPrecision.lean) complete the local argument.

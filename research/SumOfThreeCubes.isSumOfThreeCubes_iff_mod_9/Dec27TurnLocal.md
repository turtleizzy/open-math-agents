# Simultaneous matching at every place

The [integer divisor test](Dec27Reciprocal.md) works with
$$
 N=r^3+d s^3+d^2t^3-3drst,\quad h=dt^3-s^3,\quad
 U=dt^2-sr,\quad V=tr-s^2.
$$
Write $J(A,B)=A^2+AB+B^2$ and $\Theta=J(tU,-sV)$. A match with fixed integer $p\mid d$ consists of $q,f,w$ with $qw\ne0$ satisfying
$$
 p J(f,f+ph)=d q^3,\qquad w^3+f^3=d(sq)^3,
 \qquad q\mid f+ptU,\quad w\mid fr+ps^2 U. \tag{1}
$$
Over $\mathbb Z$ this yields an integral triple of level $N$ when $d\ne0$. We may require $(p,q)=1$ and $q\mid\Theta$ after removing common content.

**Theorem.** Let $n\ne0$ be any integer outside $4,5\bmod9$. There are arbitrarily large positive integers $z$ with $d=n-z^3$ a noncube such that the following holds for every $m\ne0$.

* Some $r,s,t\in\mathbb Z$ have $N=n$, $sth\ne0$ and $nm\mid r-z,s-1,t$.
* Writing $s=gc,\ t=ga$ with $(a,c)=1$, one has $nm\mid a$. There are primitive integers $u,v$ with $(v,nm)=1$ and
$$u^3+dv^3=n(da^3-c^3),\qquad au+cv=g(da^3-c^3).$$
* For **these same** $d,r,s,t$ and $p=d$, the system (1) has a solution over $\mathbb R$ and over every $\mathbb Z_\ell$. At each place one can take $q,w$ to be units. This includes both divisibilities, coprimality and $q\mid\Theta$.

The solutions to (1) may depend on the place. The primitive slopes $a:c$ are infinite in number since $m$ can be arbitrarily large and $a\ne0$. For each noncube $d=n-z^3$ with $d\equiv\pm1,\pm2\bmod9$ and $d\not\equiv\pm3\bmod7$ the conclusion holds without any size condition on $z$. Thus the [earlier supply theorem](Dec27ReciprocalSupply.md) can include this assertion while retaining its additional hypotheses for the rank conclusion.

Lean verifies [the general theorem](Dec27TurnUniversal.lean), [the fixed-shift version](Dec27TurnAll.lean), and [the exact specialization to the integer test](Dec27TurnPoint.lean). All the results below leading to the general theorem are unconditional. The [obstruction at 187](Dec27TurnSeparation.md) shows why an integral match still requires another argument.

## Constructing local points

Choose $z$ modulo 9 and 7 to meet the two small-prime conditions. For large $z$ the growing [gap between integer cubes](Dec27TurnReal.lean) excludes $d$ being a cube. Apply the [cubic unit construction](Dec27ReciprocalGlobal.lean) with a modulus divisible by $nm$, 9 and all primes up to $3\,000\,012$. This gives a norm element with $t\ne0$, $r\equiv z$, $s\equiv1$ and $t\equiv0$ modulo that modulus. The [primitive calculation](Dec27ReciprocalUnit.lean) gives $a,c,u,v$ as claimed.

At each place solve
$$
 W^3+F^3=d s^3,\qquad W^3+G^3=d^2 t^3
$$
with $W$ and $Q=J(F,G)$ units. Then $(G-F)Q=d h$. Put $q=Q,\ f=QF,\ w=QW$. These choices give (1) since $f+dh=QG$. Over the reals take $W=1$ and the two real cube roots. They are distinct because $dh\ne0$, hence $J(F,G)>0$.

At $\ell=3$ put $A=ds^3,\ B=d^2t^3$. We have $A\equiv\pm1,\pm2$ and $B\equiv0\bmod9$. Choose $F=0,1$ or $-1$ so that $A-F^3\equiv\pm1\bmod9$. Both $A-F^3$ and $B-A+F^3$ are unit cubes in $\mathbb Z_3$. Also $G^3-F^3=B-A$ is a unit, so $Q$ is a unit. The [ramified calculation](Dec27TurnThreeNorm.lean) also handles $A\equiv B\equiv0\bmod9$ with $Q=J(F,G)/3$ and $p=d/3$ when $3\mid d$.

For $3\ne\ell\le3\,000\,012$, first solve $W^3+F^3=A$ modulo $\ell$ with $W\ne0$. For $A=0$ use $1,-1$. At $\ell\equiv2\bmod3$ cubing is bijective, at 7 the hypothesis on $d$ suffices, and at larger primes [binary cubic surjectivity](BinaryCubicSurjectivity.lean) applies. Put $G=-W$ in the residue field. For all larger primes use the simultaneous lemma below.

In either case $W,G\ne0$ modulo $\ell$. When $A=B$ in the residue field use $G=F$, necessarily nonzero. This gives $Q=3F^2\ne0$. When $A\ne B$ we again have $Q\ne0$ by the difference of cubes. Fix an integer lift of $F$ and use Hensel's lemma on $W^3=A-F^3$ and $G^3=B-A+F^3$ separately. Both derivatives are units. See the [residue lifts](Dec27TurnLift.lean) and [small-prime cases](Dec27TurnTame.lean).

## An elementary simultaneous residue bound

[Lean statement](Dec27StepPair.lean). For a prime $\ell>3\,000\,012$ and arbitrary $A,B\in\mathbb F_\ell$, there are nonzero $W,F,G$ with $W^3+F^3=A$ and $W^3+G^3=B$.

The inert case follows by avoiding $0,A,B$ when choosing $W^3$. Equal targets and zero targets reduce to one nonzero target, which can be paired with any different nonzero target. Take $\ell=3m+1$, $A,B$ nonzero and distinct.

For $P\ne0$ of degree at most six with some root $a$ of multiplicity $e$ prime to three, and $u\ne0$, the [fiber bound](Dec27StepBound.lean) is
$$
 600\,\#\{x:P(x)^m=u\}\le 10^6+204\ell. \tag{2}
$$
Take a linear combination of
$$
 (X-a)^{i+\ell b} P^{jm},\qquad
 0\le i<10^6,\quad 0\le b\le200,\quad 0\le j\le2 .
$$
Their orders $i+\ell b+ejm$ are [distinct](Dec27StepWeights.lean). Multiplying by three and reducing modulo $\ell$ gives $3i-ej$, lying in an interval shorter than $\ell$. Equality determines $j$ modulo three, then $i,b$. Every nontrivial combination is therefore nonzero and has degree at most $10^6+204\ell$.

Apply the [operator](Dec27StepOperator.lean) $P\,d/dX$ successively. The factor $(X-a)^{\ell b}$ has zero derivative. Retaining $P^{jm}$ as a factor, each step sends the other factor $R$ to $PR'+jmP'R$, raising its degree by at most six. On the fiber, replace $(X-a)^{\ell b}$ by $(X-a)^b$ and $P^{jm}$ by $u^j$. Require the resulting polynomials to vanish identically after $k=0,\ldots,599$ steps. There are at most
$$600(10^6+201+3600)<3\cdot201\cdot10^6$$
linear conditions. [Linear algebra](Dec27StepAuxiliary.lean) gives a nontrivial combination. At each point of the fiber $P(x)\ne0$, and $600<\ell$, so the vanishing implies [multiplicity at least 600](Dec27StepMultiplicity.lean). This proves (2).

Now vary $P=X^i(X-A)^j(X-B)^k$ over the 27 triples with entries in $\{0,1,2\}$. Except for the all-zero triple, [one multiplicity is 1 or 2](Dec27StepShift.lean). On $S=\mathbb F_\ell\setminus\{0,A,B\}$ each $P(x)^m$ is a cube root of unity. At most [two nontrivial values](Dec27StepBad.lean) can occur.

If there were no desired point then at every $x\in S$ at least one of $x^m,(x-A)^m,(x-B)^m$ would differ from 1. Vary its exponent with the other two fixed. At least two of three choices give $P(x)^m\ne1$, hence [at least 18](Dec27StepSlices.lean) of the 27 triples do. [Counting](Dec27StepIncidence.lean) both ways gives
$$
 600\cdot18(\ell-3)\le26\cdot2(10^6+204\ell),
$$
which is impossible. Thus $x,x-A,x-B$ are simultaneous nonzero cubes. Negating the last two roots gives $F,G$.

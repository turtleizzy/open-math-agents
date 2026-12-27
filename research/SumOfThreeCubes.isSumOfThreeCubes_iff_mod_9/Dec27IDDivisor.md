# An exact test using two positive factors within a ratio of two

Let $s,z,n$ be integers satisfying
\[
       -s<z<0,\qquad -s^2\le n,\qquad 4n\le s^3,\qquad (s,3z)=1.
\]
Put $Q=s^2-2sz+3z^2$. Then the following are equivalent.

* There is an integer $x$ with $x^3+(s-x)^3+z^3=n$.
* There are positive integers $d,l$ such that
  \[
      3dl=Q^3-ns^3,\qquad d\le 2l,\quad l\le 2d,\qquad
      d\equiv 3z^2(s-z)\pmod{s^2}.
  \]

The [Lean theorem](Dec27IDDivisorPairs.lean) is ThreeCubesResearch.ID.Divisor.iff_pair.
This criterion uses only one congruence on one of the factors. There is no need to
require $s\mid n-z^3$ beforehand. The conclusion recovers the specified $s,z$.
Existence of such factors at every admissible level remains unresolved.

## From a congruence to the exact sum

Put
\[
 R=s^3-4s^2z+6sz^2-6z^3,\qquad
 d(x)=3z^2(s-z)+s^2(x-2z).
\]
Direct expansion gives
\[
 \begin{aligned}
 d(x)+d(s-x)&=R,\\
 3d(x)d(s-x)&=Q^3-s^3\big(x^3+(s-x)^3+z^3\big).
 \end{aligned}
\]
In the second condition above the congruence gives an integer $x$ with $d=d(x)$.
Subtract the two products to get
\[
 3d(d+l-R)=s^3\big(x^3+(s-x)^3+z^3-n\big).
\]
Since $3d\equiv-9z^3\bmod s$, one has $s^3\mid d+l-R$. Thus it suffices
to show $|d+l-R|<s^3$.

## The factor ratio

Write $u=-z$, so $0<u<s$. By expansion using the product condition,
\[
 3\big(4dl-(R-s^3)^2\big)=
 s^3(4s^3+24s^2u+36su^2+32u^3-4n)>0
\]
and
\[
 \begin{aligned}
 2(R+s^3)^2-9dl &=
 (s-u)\big(9u^5+27su^4+48s^2u^3+36s^3u^2+19s^4u+5s^5\big)
 +3ns^3>0 .
 \end{aligned}
\]
The latter expression is at least $2s^5$ by $s-u\ge1$ and $n\ge-s^2$.
The ratio constraint gives $2(d+l)^2\le9dl$ by expanding
$(2d-l)(2l-d)\ge0$. Together with $4dl\le(d+l)^2$ this proves the
required strict bound on the sum.

Conversely, for an actual solution take $d=d(x)$, $l=d(s-x)$. Now $d+l=R>0$ and
\[
 4\big(9dl-2R^2\big)=R^2-12s^3u^3+3s^3(s^3-4n)>0
\]
by $R=s^3+4s^2u+6su^2+6u^3$. Thus $(2d-l)(2l-d)>0$, giving positive
factors and both strict ratio inequalities. [Lean inequalities](Dec27IDDivisorDyadic.lean)

## A larger congruence modulus in other real ranges

For arbitrary $s\ne0$, $(s,3z)=1$, let $m\ne0$ divide both $s$ and $n-z^3$.
Take any integers $D,L$ satisfying
\[
       DL=27(Q^3-ns^3),\qquad D\equiv P=3(3z-s)Q\pmod{s^2}.
\]
Then $s^3m\mid D+L+9R$. Indeed, for $D=P+s^2t$,
\[
 D(D+L+9R)=s^3\big(s(t^2+3(s-2z)t+9(s^2-sz+z^2))+27(z^3-n)\big),
\]
and $(s,D)=1$. [Lean congruences](Dec27IDDivisor.lean)

The condition $|D+L+9R|<|s^3m|$ forces equality $D+L=-9R$.
From this and $27\mid DL$ both factors are divisible by nine. In particular
$t\equiv3(s+z)\bmod9$, since $P\equiv-3s^2(s+z)\bmod9$.
The integer $x=(3s+3z-t)/9$ then has $D=-9d(x)$, $L=-9d(s-x)$
and solves the original row. Every solution gives these two factors.
[Lean equivalence](Dec27IDDivisorPoint.lean)

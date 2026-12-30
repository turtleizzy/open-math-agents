# A sextic section and a fourth power at every new denominator prime

Fix \(n\in\mathbb Z\) with \(n\equiv2\bmod9\), allowing either sign. Negating every entry of a triple gives the class \(-2\bmod9\). Put
\[
       c(n)=(n^2-7n+1)/9,\qquad
       \epsilon=\begin{cases}1&n\equiv1\bmod5,\\0&\text{otherwise}.\end{cases}
\]

* There is a rational section of \(x^3+y^3+z^3=n\) with maximum numerator degree six and **exact common denominator** \(n^2|c(n)|\), prime to three. Both \(n\) and \(5\) are respectively a fourth power and a square modulo \(|c(n)|\). Here \((c(n),n)=1\).
* For every finite set of primes \(S\) there are infinitely many distinct exact common denominators
\[
                             n^2 5^\epsilon q
\]
with \(q\) coprime to \(30n\) and all of \(S\), such that **both** \(t^4=n\) and \(v^2=5\) have solutions modulo \(q\). Thus one can obtain pairwise coprime residual factors \(q\).
* There are infinitely many pairwise coprime positive noncube levels \(N\equiv2\bmod9\) with primitive **integral** triples of height \(\asymp\sqrt N\) having one pair sum a cube. These levels have the specific shape \(a^7 b^5\).

For negative residue \(-2\), use the sign-normalized argument \(-n\) in the congruences. The factor \(5^\epsilon\) belongs to this construction. The denominators need not be one at a given level. Compare the [degree-three restriction](Dec27IDSection.md) and the [sections in the classes \(\pm3\)](Dec29AGISplitSeven.md).

## The chart

For \(u,b\in\mathbb Z\), put
\[
\begin{aligned}
 a&=9u+2b,& C&=9u^2-3ub-b^2,& d&=a^2 b C,\\
 X&=-648u^6+243u^5b+891u^4b^2-216u^3b^3-351u^2b^4-90ub^5-7b^6,\\
 Y&=-(ab)^3-X,&
 Z&=ab(108u^4-27u^3b+36u^2b^2+24ub^3+3b^4).
\end{aligned}
\]
Then
\[
\begin{aligned}
 X^3+Y^3+Z^3 &= a b^2 d^3,\\
 9 C&= a^2-7ab+b^2,\\
 (3u)^4-ab^3&=C(9u^2+3ub+2b^2),\qquad
 (6u-b)^2-5b^2=4C.                                            \tag{1}
\end{aligned}
\]

Here is the cancellation giving degree six. In the [moving split chart](Dec29AGISplitChart.md) use its parameters \(u=1,r=-1\). At level \(n\) this gives
\[
 D=-3(n^2-7n+1),\quad P=27n,\quad
 Q=(n-2)(2n^2+10n-1),\quad R=9n(n-2).
\]
For \(s=P/D,\ q_0=Q/D,\ z_0=R/D\) one has \(4n=s^3-s q_0^2+4 z_0^3\). The [rotation](Dec26GCRotate.md) preserving \(s\) can be seen by using
\[
    x+y=s,\qquad x-y=-tq_0/3,\qquad z=(t-1)z_0/2 .
\]
The two roots of \(t^2=-3\) give conjugate points on the level. The rational third intersection has
\[
           t=3-2P Q^2/(3R^3).
\]
In the difference, the factor \((n-2)^3\) in \(Q^3\) cancels that in \(R^3\). In the last coordinate \(Q^2/R^2\) has the corresponding cancellation. This gives \((X,Y,Z)/d\) above for \(u=(n-2)/9,\ b=1\). The polynomial identity includes \(n=2\) even though that particular line has degenerated. The general form comes by using level \(a/b\) and multiplying all three entries by \(b\).

Suppose \((a,b)=1\) and \(ab\ne0\), so \(3\nmid ab\). By (1), \(C\ne0\), \((C,ab)=1\) and \(3\nmid C\). The pair sum alone has exact denominator \(|C|\). Direct expansion gives
\[
     6561 X\equiv b^6\bmod a,\qquad
     6561 X\equiv-8a^6\bmod b .
\]
Consequently the common denominator is exactly \(|d|/\gcd(8,b)\). In fact primes dividing \(a\) cannot cancel and the common part of \(X,b\) is precisely \(\gcd(8,b)\), which also divides \(Y,Z\). This proves the first assertion on taking \(b=1\).

## Removing prescribed primes outside the fixed factors

Choose a large integer \(k\equiv1\bmod9,\ k\equiv0\bmod5\), and use
\[
        s=c(n k^4),\qquad n'=n s^{12},\qquad
        q=s^{28}|c(n')|/5^\epsilon .
\]
For any \(m\equiv2\bmod9\) we have \(c(m)\) odd and prime to \(3m\). Hence \(s^{12}\equiv1\bmod9\) and \(s\) is prime to \(30nk\). Also \(n'\equiv n\bmod5\). The identity \(36c(n')=(2n'-7)^2-45\) shows \(v_5(c(n'))=\epsilon\). Applying the first assertion at \(n'\) and dividing the triple by \(s^4\) gives exact denominator \(n^2 5^\epsilon q\), since at each prime dividing \(s\) the numerator \(X\) is a unit.

For a prime \(p\mid q\), either \(p\mid s\) or \(p\mid c(n')\). The formulas (1) with \(b=1\) at the corresponding argument \(n k^4\) or \(n s^{12}\) give a fourth root of \(n\) after dividing by \(k\) or by \(s^3\). They also give a square root of five. As \(p\nmid30n\), these roots lift to all powers, so the Chinese remainder theorem supplies roots modulo \(q\).

At \(p\ge7\) the condition
\[
             c(n k^4)c\big(n c(n k^4)^{12}\big)\ne0\bmod p
\]
excludes at most 200 residues of \(k\), by the polynomial degree when \(p\nmid n\), and none when \(p\mid n\). At \(7\le p\le200\) one of \(0,1,2,3,4\) works, as checked by this complete enumeration.

```python
from math import isqrt
for p in range(7, 201):
    if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        continue
    def c(m):
        return ((m*m - 7*m + 1) * pow(9, -1, p)) % p
    for n in range(p):
        assert any(c(n*k**4) * c(n*c(n*k**4)**12) % p for k in range(5))
```

Thus we can impose the exclusions by CRT together with the two initial congruences. In each resulting progression \(q\) tends to infinity with \(k\).

## Pell values with no residual denominator

Take Fibonacci numbers \(F_0=0,\ F_1=1,\ F_{j+2}=F_{j+1}+F_j\). Set
\[
       j\equiv11\bmod48,\quad j\ge11,\qquad
       a=F_j,\quad b=F_{j-4},\quad u=F_{j-3}/3 .
\]
These satisfy \(a=9u+2b,\ C=-1\). Indeed at \(j=7\) the data are \(a=13,b=2,u=1\). Increasing \(j\) by four replaces \((u,b)\) by \((5u+b,9u+2b)\), preserving \(C\) and replacing \(a\) by \(7a-b\). Thus \((a,b)=1\) by the initial values. Both \(a,b\) are odd since Fibonacci numbers are even exactly at indices divisible by three.

The triple \((-X,-Y,-Z)\) has level \(N=a^7 b^5\) by (1). Its pair sum is \((ab)^3\), with \((X,Y)=1\) by the two congruences for \(6561X\). Since \(a\asymp b\) and \(u\ll b\), the forms and the pair sum give height \(\asymp b^6\asymp\sqrt N\). We have \(N\equiv 2\bmod9\) by \(a\equiv2b\bmod9\). Modulo seven the Fibonacci pair returns to \((0,1)\) after sixteen steps. Thus \(N\equiv F_{11}/F_7\equiv2\bmod7\), a noncube.

To make the levels pairwise coprime, at each step let \(L\) be a common period of the Fibonacci pairs modulo all the primes dividing the earlier levels. Such periods exist since the recursion is invertible on a finite set. In addition to \(j\equiv11\bmod48\) impose
\[
   j\equiv1\bmod5,\qquad
   j\equiv-1\bmod p\quad(p\mid L,\ p\ge7\text{ prime}).
\]
Then \(j,j-4\) are both coprime to \(L\). The recursion matrix to the \(m\)-th power has off-diagonal entries \(F_m\) and diagonal entries \(F_{m+1},F_{m-1}\). If \(F_m\) vanishes modulo one of those earlier primes, this power is scalar. When \(m\) is coprime to \(L\), taking a further power inverse to \(m\bmod L\) would make the original matrix scalar, impossible. This proves the claim for arbitrarily large new indices.

## Verification scope

[Dec29AGITwo.lean](Dec29AGITwo.lean) checks the identities (1), the pair sum, both congruences for \(X\), the coprimalities and exactness for odd \(b\), exactness after scaling, the Pell transition and the integral triple at \(C=-1\). The construction of the section, the even-\(b\) cancellation, the simultaneous exclusions and the Fibonacci consequences are written arguments.

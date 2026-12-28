# A Pell equation at levels divisible by three

Let $n=3m$ with $m\ne0$. Take $x+z=mA,\ y=mY,\ x-z=d$.
In this note $A,Y,d$ are integers. The cube equation becomes
$$
                 3 A d^2+m^2(4Y^3+A^3)=12 .
$$
Impose $4Y^3+A^3=3Q^2$, then seek
$$
                 A d^2+(mQ)^2=4,\qquad d\equiv mA\bmod2.              \tag{1}
$$
For $A<0$ this asks for a prescribed trace $mQ$ on a Pell conic.
Use the specialization
$$
 3A=v(4u^3+v^3),\quad 3Y=u(u^3-2v^3),\quad
 9Q=2u^6+10u^3v^3-v^6.                                                \tag{2}
$$
The polynomial identity for $4Y^3+A^3$ and the recovery
$x=(mA+d)/2,\ z=mA-x$ are [checked in Lean](Dec27CRPellReturn.lean).

This paper proves that the system (1)–(2) has integral solutions at
every finite place and a real solution with $A<0$ if and only if
$3\nmid m$ and $4\nmid m$. In those cases it therefore admits integral
solutions of all congruences at once for any given finite modulus.
There is no proof here that one integer point satisfies (1) exactly.

## Necessary restrictions

Even without (2), the square condition and (1) fail when $3\mid m$ or
$4\mid m$. These obstructions are [verified in Lean](Dec27CRPellReturn.lean).
For $3\mid m$ one would have $A d^2\equiv4\bmod9$ and therefore
$A\equiv1\bmod3$. The discriminant condition gives $Y\equiv-1\bmod3$,
hence $3Q^2\equiv-3\bmod9$, impossible.
For $4\mid m$ the parity requirement makes $d=2e$ even, and
$Ae^2\equiv1\bmod4$ follows from (1). But $A\equiv1\bmod4$ contradicts
$A^3\equiv3Q^2\bmod4$.

## Places two, three, infinity

Suppose $3\nmid m$ and $4\nmid m$. We regard $A,Y,Q$ as the forms
(2) on $u,v$. Over the reals use $v=1$ and sufficiently large negative
$u$ so $A<0$ and $|mQ|>2$.

At two recall that every unit $1\bmod8$ has a square root and a
sixth root in $\mathbb Z_2$. Indeed a square root modulo $2^i$ for
$i\ge3$ is adjusted at the next bit by adding $2^{i-1}$, and the
cube root of any odd unit exists by ordinary lifting.
For odd $m$ use $u=0,\ v=1$. Then $d^2=3(4-m^2/81)$ is $1\bmod8$
and $d$ is odd. For $m=2b$ with $b$ odd, set $d=0$ and choose the
sign so $Q=\pm1/b\equiv3\bmod4$. If the latter is $7\bmod8$ use
$u=0$ and $Q=-v^6/9$. If it is $3\bmod8$ use $u=v$ and
$Q=11v^6/9$. Both give a sixth root problem as above.

At three take $v=1,\ u=-1+3t,\ d=0$. The three forms are integral.
Choose the sign in $Q=\pm2/m$ to give $Q\equiv-1\bmod3$.
After substitution $(Q+1)/3$ is an integral polynomial in $t$
congruent to $2t$ coefficientwise modulo 3. Ordinary lifting suffices.

## Odd primes above three

For $p>3$ let $\chi$ denote the quadratic character on $\mathbb F_p$,
extended by zero. Take $t=u/v$ with $v$ a unit and put
$$
       a=(4t^3+1)/3,\qquad q=(2t^6+10t^3-1)/9 .
$$
It suffices to arrange
$$
                  a\ne0,\qquad \chi(a(4-m^2q^2v^{12}))\ne -1.
$$
A nonzero square permits a nonzero $d$ and lifting in $d$.
If the character vanishes use $d=0$ and lift in $v$ at fixed $t$,
since the derivative $12m^2 q^2 v^{11}$ is then a unit.

For $c,e$ nonzero one has
$$
       \left|\sum_{s\ne0}\chi(c-e s^k)\right|\le 1+(k-1)\sqrt p.
$$
Indeed the multiplicity of $w\ne0$ as a $k$-th power is the sum
of multiplicative characters $\psi(w)$ for $\psi^k=1$. Substituting
$w=c z/e$ reduces to Jacobi sums
$\sum_{z\ne0}\psi(z)\chi(1-z)$ up to factors of modulus one.
The principal character contributes modulus one. For nonprincipal
$\psi$ with $\psi\chi$ principal, substituting $z/(1-z)$ gives
modulus one. Otherwise the modulus is $\sqrt p$. For this last claim,
let $G(\tau)=\sum_{s\ne0}\tau(s)\exp(2\pi i s/p)$. Squaring its
modulus and grouping by the ratio of the indices gives $p$ for
nonprincipal $\tau$, since the inner sum is $p-1$ at ratio one
and $-1$ otherwise. Grouping $G(\psi)G(\chi)$ by the sum of the
indices gives the Jacobi sum times $G(\psi\chi)$, with the zero
sum of indices contributing zero. This proves the bound.

For $p\ge131$ and $p\nmid m$ take $t=0$. The bound with $k=12$
is strictly less than $p-1$, so $v$ can be chosen as required.
If $p\mid m$, set $v=1$ and choose $t$ with $\chi(a)=1$. The bound
with $k=3$ suffices since at most three values make $a=0$.

The following finite check returns no exceptions for $5\le p<131$.

```python
for p in range(5, 131):
    if any(p % j == 0 for j in range(2, p)):
        continue
    squares = {i*i % p for i in range(p)}
    for m in range(p):
        for t in range(p):
            a = (4*t**3+1)*pow(3,-1,p) % p
            q = (2*t**6+10*t**3-1)*pow(9,-1,p) % p
            if a and any(a*(4-(m*q*v**6)**2) % p in squares
                         for v in range(1,p)):
                break
        else:
            raise AssertionError((p,m))
```

For a fixed finite modulus take the indicated local congruences on
$u,v,d$, retaining enough extra digits at 3 to divide exactly in (2)
and retaining the parity at two. Then the Chinese remainder theorem
gives simultaneous integer inputs. Their representatives can be
chosen with $A<0$ by taking $v>0$ and $u$ sufficiently negative.

## Why a rational-root Pell substitution fails here

The alternative $A=q^2$ would give the square condition in the
discriminant of $T^3+3YT+q^3$. When $3\nmid m$ an integral solution
of the original marked cube equation has all coordinates congruent to
the same unit modulo three, hence $q$ and $Y$ must be units.
A rational root $r$ would be integral. Then $r\equiv-q\bmod3$,
hence $r^3+q^3\equiv0\bmod9$, contradicting $3\nmid Yr$.
This obstruction does not apply to (2).

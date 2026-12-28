# Removing one power of the denominator

Use the [balanced construction](Dec28Balance.md), with
$\theta^3=n$, $J=1+2\omega$, $\ell(x+y\omega)=x+y$ and $N$ the cubic norm.
For its parameters $C,D,U$ set
\[
  \alpha=C+D\theta,\quad A=C^3+nD^3,\quad W=C^3-nD^3,\quad
  r=At,\quad Q=3Cr+J\alpha U.
\]
Assume $D\mid C+3r^2$. The [integral row theorem](Dec28SingleFactor.lean)
gives integers $Y,g$ and an Eisenstein integer $V$ with
\[
   Y^3-n=g |V|^2,\qquad V=N(1+t\alpha Q),\qquad
   D^3 g\equiv W\pmod{t^2}.
\]
In particular $A\mid r$ suffices. The [norm argument](Dec28SingleNorm.lean)
uses $\alpha P=A(1+t\alpha Q)$, hence
$N(P)=A^2 N(1+t\alpha Q)$. This is an identity of norms and only
requires cancelling the nonzero scalar $A$.
Also $N(G)$ is a polynomial in $r^2$ with constant term $A^2 W$.
This explains the congruence modulo $t^2$ after cancelling $A^2$,
since $D^3\mid N(G)$ and $\gcd(A,D)=1$.

If $g=|T|^2d$, the transfer to $TV$ gives $Y^3-n=d|TV|^2$.
Write $f(T)=|T|^2\ell(T)$. Since $V\equiv1\bmod t$ we have
\[
 W-D^3f(T)\equiv D^3|T|^2(d-\ell(TV)) \pmod t.
\]
Thus **exact closure forces $t\mid W-D^3 f(T)$**.
[Lean proof](Dec28SingleResidue.lean)

For $D\ge2$, $C>(|n|+2)D$ and $2|D^3 f(T)-C^3|<C^3$ the
[constant term](Dec28SingleBound.lean) has absolute value strictly
between zero and $A$. This excludes [all multiples of $A^2$](Dec28SingleExclude.lean)
in that window. A [stronger height estimate](Dec27CREstimate.md)
for the normalized seeds used in relative approximation excludes every
multiple of $A$ under $D^3|T|^2\le 2C^3$.

These restrictions apply to the displayed construction. Other
parametrizations and arbitrary integral solutions remain outside the argument.

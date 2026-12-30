# One ordinary determinant test after filtering the denominator

Fix a cube-free integer \(n\equiv 2,3,6,7\bmod 9\) and a nonzero rational
input \(z=b/c\) in lowest terms with \(c>0\). Let \(B=b^3,\ N=nc^3\) and
\[
 \Theta=8B^2+11BN+8N^2,\qquad
 D=\begin{cases} d & d\text{ odd},\\ 8d & d\text{ even}.\end{cases}
\]

**Theorem.** An integral output of the [rotated secant](Dec26GURotateSecant.lean)
at \(z\) exists exactly when the following finite test succeeds.

1. Choose \(d>0\) with \(D\mid\Theta\), omitting even \(d\) when \(n\)
   is even. Choose any signed \(p\mid B-N\) with \(\gcd(p,bcd)=1\).
2. Put \(v=(B-N)/p,\ t=(d^3v-2p^2)/(9bc)\) and require \(t\) integral.
3. Form \(J=9b^2t^2v-3pnc(p^2+6bct)-3n^2d^3c^4\). The last test is
   \[
                   \boxed{J\mid 3pn(B+N).}
   \]

For a successful choice \(w=3pn(B+N)/J\), the following are integers with
\(x^3+y^3+u^3=n\).
\[
 y=\frac{p(p^2+4bct)w-pnc^2+btv}{db^3},\quad
 u=\frac{nc^2-(p^2+3bct)w}{b^2},\quad x=d^2w-y.
\]
All the denominator restrictions in step 1 can be imposed before choosing
\(p\). This removes the inverse and shifted modulus in the
[earlier test](Dec30QCSingle.md). There is still no proof of existence
as \(z\) varies. The exact equivalences and the stand-alone implication
to the original representation predicate are [exact_iff, Seed.raw_iff and
Seed.raw_represents](Dec30QCExactIff.lean).

## Proof of the sharper denominator condition

Let \(Y\) denote the numerator in the formula for \(y\). The
[earlier cancellation](Dec30QCSingle.md) gives integral \(u\) and
\(b^3\mid Y\) from the primitive input equations and \(Jw=3pn(B+N)\).
To recover \(db^3\mid Y\) we prove a transfer identity.

First, at any integral output, \(d\mid\Theta\) by
[Data.denominator](Dec30QCRatDen.lean). If \(n,d\) were both even,
\(d^2w\mid n-u^3\) would give \(2\mid u\). As \(p^2+3bct\) is a unit
modulo \(d\), the formula for \(u\) then gives \(2\mid w\). Thus
\(8\mid n\), contradicting cube-freeness. [Data.parity](Dec30QCExactTwo.lean)

Henceforth assume only \(d\mid\Theta\) and that \(n,d\) are not both
even, in addition to the primitive input and determinant equations.
We have \(3\nmid d\). If \(d\) is odd then \(\gcd(bc,d)=1\) by the
equation \(2p^2+9bct=d^3v\). If \(d\) is even then \(2\mid bc\)
by \(\Theta\), and dividing the equation by two gives
\(\gcd((bc/2)t,d)=1\). In either case writing \(Y=b^3q\) gives
\[
             db^3\mid Y\iff d\mid q\iff D\mid c^3Y.
\]
[Seed.outer_pair](Dec30QCExactFactor.lean)

Use the identities
\[
\begin{aligned}
 9c^2J &=p^3(4B+5N)+d^3(d^3v^3-4p^2v^2-18pNv-27N^2),\\
 9cY &=pc(p^2+4d^3v)w-p(2B+7N)+d^3v^2.
\end{aligned}
\]
They follow by substituting the input equations. Combining them with
\(Jw=3pn(B+N)\) and \(pv=B-N\) gives
\[
 81c^3JY+p^4\Theta=d^3H,\qquad
 H=27BN\big(p(7B+2N)-d^3v^2\big)+v^3(d^6v^2-6d^3p^2v+12p^4).
\]
[Seed.transfer](Dec30QCExactIdentity.lean)

To see \(\gcd(J,d)=1\), an odd prime dividing both must divide
\(4B+5N\) and \(\Theta\). But
\(25\Theta-(4B+5N)(23B+40N)=108B^2\), impossible by the previous
coprimalities. For even \(d\), if \(J\) were even then \(bJ\)
would give \(2\mid b^3v\) as \(2\nmid t\) and \(2\mid bc\).
Thus \(2\mid b^6=p b^3v+n(bc)^3\). Now the first identity for
\(9c^2J\) gives \(2\mid c\), impossible.
[Seed.det_unit](Dec30QCExactUnit.lean)

Finally \(D\mid d^3H\) since for even \(d\) both \(bc\) and \(H\) are
even. As \(D\mid d^4\), both \(81J\) and \(p^4\) are units modulo \(D\).
The transfer identity proves \(D\mid\Theta\iff D\mid c^3Y\) and
hence \(D\mid\Theta\iff db^3\mid Y\). This proves necessity and
sufficiency. [Seed.theta_iff](Dec30QCExactTransfer.lean)

The named theorems were checked using Lean 4.33.1 with only
`propext`, `Classical.choice` and `Quot.sound`.
After the prerequisites in [the earlier test](Dec30QCSingle.md),
the additional modules compile in the following order, omitting the
common `Dec30QC` prefix.

```
ExactIdentity ExactTwo ExactFactor ExactUnit ExactTransfer ExactIff
```

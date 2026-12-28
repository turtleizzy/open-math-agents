# Correcting the complex rounding error with a second cube

The [direction theorem](Dec28Fraction.md) holds with the larger range
\[
                         0<\lambda<5/216.
\]
The count of distinct $Y$ is unchanged. The construction works on either
side of the limiting curve, including at its two coordinate axes.
As before it gives nonzero errors. All the arithmetic in the selection
below is formalized in [Anchor.twice](Dec28DoublePrescribe.lean).
The estimates in the complex plane and the conclusion about $\lambda$
are on paper.

Use the notation of the direction theorem with the signed level now
called $n$. Keep the same $K,i,\beta=V(i),T$. We want
$\gamma=H\alpha$ with $\alpha$ close to $W_*=\beta T/H$.
Here $|W_*|\asymp i^6$. This time use two Eisenstein integers $A_1,B_1$
and put
\[
                  \alpha=A_1^3-n B_1^3 .
\]

* Choose a complex cube root of $-W_*/n$ and round both Eisenstein
  coordinates to multiples of $K$, obtaining $B_1$. Thus $|B_1|\asymp i^2$,
  the rounding distance is $O(1)$ and $W_*+nB_1^3=O(i^4)$.
* Take a complex cube root $L$ of this remainder. It has size
  $O(i^{4/3})$. Write $L=L_0+\omega L_1$ in real coordinates. Use
  $l=\lfloor L_1/K\rfloor$, $a=\lfloor(L_0-1)/K\rfloor$ in
  [the selection theorem](Dec28DoublePrescribe.lean). It gives
  $A_1=1+Kx+\omega Kj$ with $l\le j\le l+3$ and
  $a\le x\le a+28^{\nu(|P_*|)}$, where $P_*$ is defined below.

To see that the loss is small, write $y=Kj$, $B_1=b_0+\omega b_1$.
We use
\[
 P_*=-27N(\beta)N(B_1)
 (y^3+nb_0^3)(y^3-nb_1^3)(y^3-n(b_0-b_1)^3).
\]
[Four choices](Dec28DoubleFour.lean) avoid zero. We have
$|P_*|\ll i^{12+4+18}=i^{34}$, so the [interval loss](Dec28SiftLoss.lean)
is $i^{o(1)}$. The [sextic bound](Dec28DoubleClasses.lean) and
[sieve](Dec28DoubleSieve.lean) enforce $\gcd(P_*,N(\alpha))=1$.
The point of the three factors in $y$ is that every inert prime above
three dividing $N(\alpha)$ must divide their product by the
[explicit resultant](Dec27TransferBad.lean). At split primes not
dividing $N(B_1)$, the quotient of the two input elements in a
suitable residue field gives a [cube root](Dec27TransferSplit.lean)
of $n$. Thus the [local conditions](Dec28DoubleStep.lean) hold, and
the [same progression](Dec28DoubleAct.lean) works for $\gamma=H\alpha$.

We get $A_1=L+O(i^{o(1)})$. Cubing this last approximation gives
\[
 |\alpha-W_*|=|A_1^3-L^3|\ll i^{8/3+o(1)},\qquad
 \left|\frac{\gamma}{\beta}-T\right|\ll i^{-10/3+o(1)}.
\]
Since $i\asymp R^{1/144}$ this is $o(R^{-\lambda})$ in the claimed range.
In particular $N(\gamma)\asymp i^{12}$, so the period is still
$O(i^{24})$. The choice of $u$ and the count of distinct heights go
through as in the [first proof](Dec28Fraction.md).

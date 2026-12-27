# Interpolating an integral triple at the three branch points

Write \(s=x+y,\ d=x-y,\ M=4n,\ F(T)=T^3-M\). For an integer representation \(n=x^3+y^3+z^3\) we have
\[
                         F(s)+3sd^2+4z^3=0 .
\]
Seek polynomials \(D,Z\in\mathbb Q[T]\) with
\[
 F\mid 3TD^2+4Z^3,\qquad D(s)=d,\quad Z(s)=z,\qquad
               \deg D\le3,\quad \deg Z\le2.                       \tag{1}
\]
I will call a triple primitive **for this ordering** if \(\gcd(F(s),2z)=1\). This includes a parity requirement and is stronger than asking for coprime coordinates.

## Results

* For **every** representation with \(3\mid n,\ 9\nmid n\), (1) is possible. Every solution of (1) has cubic \(D\), with leading coefficient of denominator divisible by three. In particular two quadratic remainders cannot work. [Degree](Dec26RemSharp.lean) · [Denominator](Dec26RemDen.lean)
* For **every primitive** representation, one can take \(Z\) integral. One can take \(D\) integral if \(3\nmid n\) or \(9\mid n\), and \(3D\) integral with the denominator of its cubic term in \(D\) exactly three otherwise. The [classification](Dec26RemAll.lean) and [optimality at three](Dec26RemOptimal.lean) are in Lean.
* In the integral case the construction gives \(2\mid D(0)\) and an integral polynomial
  \[
                  R=1+(3TD^2+4Z^3)/F,\qquad \deg R\le4 .
  \]
  It has a root at \(s\). Conversely **any** integer root of any such polynomial gives a representation. Indeed \(s^3+3sD(s)^2+4Z(s)^3=4n\), and if \(s\) is odd this forces \(D(s)\) odd. If \(s\) is even, \(D(0)\) even gives \(D(s)\) even. Use \(x=(s+D(s))/2\). [Integral root theorem](Dec26RemChart.lean)
* For all levels \(3N\), including \(3\mid N\), there is an [explicit integral quartic](Dec26RemQuartic.md) incorporating the correction to the denominator. Its precise range also includes an even-pair-sum branch.

These are structural results. Finding even one suitable root at every admissible level is still open. No lower bound on the number of integer triples follows from interpolation.

## Common parameter

Let \([H]\) be the remainder of \(H\) modulo \(F\). For \(V=a+bT+cT^2\) one obtains
\[
\begin{aligned}
 A_2=[TV^2]&=M(2ac+b^2)+(a^2+2Mbc)T+(2ab+Mc^2)T^2,\\
 A_3=[TV^3]&=3M(a^2c+ab^2+Mbc^2)\\
 &\quad +(a^3+M(6abc+b^3)+M^2c^3)T+3(a^2b+M(ac^2+b^2c))T^2 .
\end{aligned}
\]
For any \(u\) set \(Z=-3A_2,\ D=6A_3+uF\). Then \(F\mid3TD^2+4Z^3\). Conversely, if \(M\) is a noncube and \(Z\ne0\), every pair of degrees at most \(3,2\) satisfying the divisibility has this form. In the field modulo \(F\), take \(V=-D/(2Z)\). Reduce \(D\) by subtracting its cubic coefficient times \(F\). The remainders are unique. [Identities](Dec26RemCore.lean) · [Extraction](Dec26RemExtract.lean)

When \(F(s)\ne0\), the two values \(d,z\) can be prescribed arbitrarily over the rationals. Put
\[
 V=1+c(T-s)(T+2s),\qquad c=(z+3s)/(6F(s)).
\]
Then \(A_2(s)=s-2cF(s)\) and \(A_3(s)=s-3cF(s)+4sc^3 F(s)^2\). Choose \(u=(d-6A_3(s))/F(s)\). This explains why one degree of freedom suffices for rational interpolation. The [same file](Dec26RemSharp.lean) gives an equivalence to the three-cubes predicate for every signed level, allowing a choice of ordering or a different triple, and requiring integrality only of \((D(s)+s)/2\) and of \(s\). The remaining rational coordinate has integral cube and hence is integral.

## Why three is necessary

Suppose \(M=3m,\ 3\nmid m\). Cubes modulo nine imply \(3\nmid s,\ z\equiv m\bmod3,\ 3\mid d\). Write the common parameter as \(V=(a+bT+cT^2)/r\) with integers \(a,b,c,r\), \(r>0\), in lowest terms. Here let \(A_2,A_3\) be computed on the **numerator**. The identities read
\[
                      z r^2=-3A_2(s),\qquad
               (d-u F(s))r^3=6A_3(s).
\]
The first forces \(3\mid r\). If \(u\) has denominator prime to three, the second forces \(9\mid A_3(s)\). The term \(sa^3\) modulo three forces \(3\mid a\). After dividing by three, the only remaining term modulo three is \(smb^3\). Thus \(3\mid b\). Write \(r=3r_1\). Dividing the first identity by nine gives
\[
             z r_1^2\equiv -m s^2 c^2\pmod3.
\]
Since \(z\equiv m\), this gives \(3\mid c\), contradicting lowest terms.

The [digit calculation](Dec26RemDetect.lean) also shows that \(27\mid A_3(s)\) alone detects all three numerator coefficients. This covers \(u=0\) directly. [Quadratic obstruction](Dec26RemRamified.lean) · [Last digit for general \(u\)](Dec26RemDigit.lean)

## Why three is sufficient

Now suppose \(\gcd(F(s),2z)=1\). Abbreviate \(F(s)\) by \(f\). The [primitive test](Dec26CuspUnit.lean) gives integers \(v,k,w\) with
\[
                 z=fk-3s v^2,\qquad d=-fw-2vz,\qquad (f,6s)=1 .
\]
Choose an integer \(t\) satisfying
\[
           2-st\equiv6v\bmod f,\qquad
           fc=3z-s^2 t+n t^2+s .
\]
The second equation defines an integer \(c\). Indeed, four times its right side is \(12z+s(2-st)^2-ft^2\), divisible by \(f\), which is odd. Put
\[
         b=t+sc,\quad a=1-sb,\quad U=2a+bT+cT^2 .
\]
The choice \(U(s)=2-st\) gives
\[
                 \bigl[TU^2\bigr]\!(s)=-12z,\qquad \bigl[TU^3\bigr]\!(s)\equiv36d\bmod f .
\]
These formulas allow us to take \(V=U/6\). Thus \(Z=-[TU^2]/12\) and the quadratic part of \(D\) is \([TU^3]/36\), before the correction by \(F\).

* When \(n=3N\), \(s\) is a unit at three. Reducing the equation for \(c\) shows \(3\mid a\). Direct expansion gives \(12\mid[TU^2]\) and \(12\mid[TU^3]\) coefficientwise. The second divisibility improves to \(36\mid[TU^3]\) if \(3\mid N\). Since \((f,6)=1\), the correction has denominator dividing three, or one in the latter case. [Seed](Dec26RemSeed.lean) · [Integral forms](Dec26RemForms.lean) · [Levels divisible by nine](Dec26RemNine.lean)
* When \(3\nmid n\), also impose \(t\equiv-n\bmod3\), compatible by CRT. Modulo three the equation for \(c\) gives \(a\equiv-c,\ b\equiv nc\), so \(U\equiv c(T-n)^2\). In the ring modulo \(F\), \((T-n)^3\) is divisible by three. Thus \(U^2\) is divisible by three and \(U^3\) by nine. Both \([TU^2]\) and \([TU^3]\) are divisible by four by the displayed expansions for \(A_i\). Hence \(Z\) and the quadratic part of \(D\) are integral. Again the correction is integral, by the congruence modulo \(f\). [Line modulo three](Dec26RemUnitSeed.lean) · [Formulas](Dec26RemUnitForms.lean) · [Lift](Dec26RemUnitLift.lean)

In the two cases giving integral coefficients the constant term of \(D\) is even, as checked in the construction of the integral charts. The same arguments work for negative levels.

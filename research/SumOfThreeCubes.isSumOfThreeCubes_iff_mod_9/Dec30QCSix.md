# Six fixed quintics suffice at valuation one

For the integer levels \(n\equiv\pm3\bmod9\), exactly **six** fixed
rational sections of numerator degree at most five are needed to
cover all marks by triples integral at three. Here a section gives
three quotients of polynomials in \(n\), with a common denominator.

The upper bound is attained by three instances of the
[rotated secant](Dec26GURotateSecant.md) and their negatives. The
lower bound is [the single-ball theorem, Section 8](Dec29AGIQuinticEdge.md),
which is on paper with Lean checks of the algebraic steps. The upper
bound, including exact necessity at every integer parameter, is checked
in Lean. The statement is local at three. It gives no general conclusion
that the three coordinates are integers.

## Formulas

At parameter \(y\), put \(x=y^3\) and
\[
\begin{aligned}
 l &= (t+1)^3+x(13t^2-10t+4)+x^2(4-5t),\\
 g &= -(t+1)^3+x(-4t^2+10t-13)+x^2(5-4t),\\
 p &= (t+2x+1)(2t^4+8t^3x+8t^3+8t^2x^2-30t^2x
       +12t^2-11tx^2-30tx+8t+8x^2+8x+2),\\
 I &= 243x^2t(1-t),\qquad X=I+p,\quad Y=I-p,\quad
 Z=-18y^2tg,\quad Q=18y^2l.
\end{aligned}
\]
Then \(X^3+Y^3+Z^3=tQ^3\), and
\(3y(Z-tQ)=(t+1-x)(X+Y)\). These formulas are checked in
[Rotate](Dec30QCRotate.lean).

One derivation starts from the [quintic norms](Dec29AGIQuintic.md).
With \(B=1+2x\), use
\[
 a=2B-7t,\qquad b=B+t,\qquad c=2B-9+2t,\qquad
 d=3t,\qquad e=3(t-1),\qquad f=-3,\qquad H=3y^2.
\]
Then \(W_1=W_0,\ J=27(B-1)^2t(1-t)=4H^3t(1-t)\).
The four output polynomials have the common factor four removed.
This parametrization appears when the linear system for the constant
terms of \(b,e\) becomes singular at the slopes
\((a_t,d_t,e_t)=(-7,3,3)\). In particular, it does not require finding
another rational point on the genus-two fibers of the
[larger norm family](Dec30QCWidth.md).

In the notation of the rotated secant, take \(z_{\mathrm{old}}=-1\),
\(g_{\mathrm{old}}=y\), \(n_{\mathrm{old}}=t\),
\(B_{\mathrm{old}}=-(1+t-y^3)/(3y)\),
\(h_{\mathrm{old}}=B_{\mathrm{old}}-y^2\). Its determinant is
\(W_{\mathrm{old}}=-l/(9y^3)\). Substituting in the pair sum, difference
and third coordinate gives the same affine outputs in the order
\((X,Y,Z)/Q\).

## The exact mark

Let \(y,k\in\mathbb Z\), \(t=3k\). Then \(Q\ne0\) and
\((X,Y,Z)/Q\) has denominator prime to three if and only if
\[
                    k\equiv-1\pmod3,\qquad y\equiv k+2\pmod9.       \tag{1}
\]
No assumption that \(k\) is a unit is necessary.

First \(3\mid Q,\ X\equiv2(2y^3+1)^3\bmod3\), forcing \(y\equiv1\bmod3\).
Write \(y^3=1+9u\); then \(y\equiv1+3u\bmod9\). Directly
\[
           81\mid Q,\qquad X\equiv-27(k+1)^3\bmod81 ,
\]
so \(k=-1+3v\). All four polynomials now have a common factor \(729\).
After dividing by this factor the pair sum is prime to three, and
\[
                        Q/729\equiv2y^2((u-v)^2-1)\pmod3.
\]
Hence integrality at three is equivalent to \(u\equiv v\bmod3\),
which proves (1). The six exact polynomial expansions are in
[RotateShift](Dec30QCRotateShift.lean). The
[exact width and cover](Dec30QCRotateBall.lean) use integers
\(d,i,j,l\) with \(3\nmid d\) and \(d(X,Y,Z)=Q(i,j,l)\).

| \(y\) | \(t=n\), class of \(n\bmod27\) | \(t=-n\), negate all outputs |
|---:|---:|---:|
| \(1\) | \(24\) | \(3\) |
| \(-2\) | \(15\) | \(12\) |
| \(4\) | \(6\) | \(21\) |

For each of these \(y\) the polynomials have degrees \(5,5,4,3\).
Primitivity follows because the roots of the pair sum are 0 and 1,
and \(p(x,0)=2(2x+1)^3,\ p(x,1)=2(x-8)(x+1)(5x-4)\)
are nonzero for \(x=1,-8,64\). The lower bound follows since a single
ball as in the cited theorem lies in at most one of the six classes
of valuation-one marks modulo 27.

As an example \(y=-2,t=15\) yields \((2,2,-1)\).
In fact \(t=-1-2y^3\) gives \((-y,-y,-1)\) whenever the denominator
is nonzero. The example comes from this equal-pair locus.

## Additional local choices

For \(n\equiv\pm3\bmod9\) fix the sign \(t=\pm n\) from (1).
Arbitrarily many more prime exclusions are possible while varying
only the integer \(y\). Here is a paper argument.

* At two take \(y\) odd, with \(y\equiv t\bmod4\) if \(t\) is odd.
  For even \(t\), \(l\) is odd and all three numerators are even.
  For odd \(t\) the formulas give \(l\equiv2\bmod4\) and all three
  numerators are divisible by four.
* For a prime \(p_0\ge5,\ p_0\ne7\), try \(y=1,-1,2\). At least
  one gives \(l\ne0\bmod p_0\). The three cubes are distinct modulo
  \(p_0\), whereas \(l\) is quadratic in \(x\) and cannot vanish
  identically. Its constant term and quadratic coefficient would
  require both \(t=-1\) and \(5t=4\).
* At seven the choices \(y=1,-1\) work unless \(t\equiv1\bmod7\).
  In that case every numerator is zero modulo seven at \(y\equiv1\),
  and at least one of \(y=1,8\) gives \(7\parallel l\). The difference
  of those two values of \(l\) is a nonzero multiple of seven modulo 49.

The Chinese remainder theorem and (1) give arbitrarily many integer
parameters simultaneously satisfying these requirements for any
prescribed finite set. The degree, primitivity, connection to the
earlier secant and the additional local choices here are on paper.
The Lean files check the polynomial identities, the three-adic
criterion and the six-way cover, with only propext, Classical.choice
and Quot.sound in the axiom reports.

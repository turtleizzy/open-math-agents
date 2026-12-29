# Primitive integral points from one family of affine conics

Use the [conjugacy model and its polynomial lifting lemma](Dec29FXGridConic.md).
For each integer \(a\), put
\[
\begin{aligned}
 D(t)&=96t^4+264t^3+150t^2+67t+9,\\
 X(t)&=-4608t^6-4608t^5-3168t^4-672t^3+6t^2+123t+4,\\
 Y(t)&=1440t^4+1080t^3+810t^2+285t+60,\\
 Z(t)&=-45-X(t),\qquad n=135D(a)^3 .
\end{aligned}
\]

At every such \(n\) there is a bounded twist as in
[Dec26Grid](Dec26Grid.md) with a genuine affine conic of hollow
conjugates. One parameter on it comes from an integral grid at scale
one and gives a primitive integral triple. The result uses the
particular polynomial in \(a\) above. It is confined to the rational
cube class of \(5\).

## The integral hit

Direct expansion gives
\[
 4(Y^3-135D^3)=45^3+3\cdot 45(2X+45)^2.
\]
The values of \(D\) at the five residues modulo 5 are \(4,1,1,4,4\)
modulo 5, so \(D(a)\ne0\) and \(n\) is a noncube. Set
\[
 P=Y/45,\qquad Q=-D/(45D(a)),\qquad R=-(2X+45)/45.
\]
The identity is \(4(P^3+nQ^3)=1+3R^2\). The ordered triple along
the curve is
\[
              \frac{D(a)}{D(t)}(X(t),Y(t),Z(t)).
\]
Thus \(t=a\) gives an integral triple. In fact \(\gcd(X(t),Z(t))=1\)
for every integer \(t\), since \(X\) takes values \(4,2,2,4,1\)
modulo 5 and equals 1 modulo 3. In particular **for integral \(t\) the
output is integral exactly when \(D(t)\mid D(a)\)**.

Choose the short integral grid lift at \(t=a\) from Dec26Grid and take
its twist and conjugate as the initial data for the polynomial lifting
lemma. That lemma works with any initial lift of the indicated point,
as it uses only the prescribed \(h(a),M(a)\). It gives a degree-two
polynomial in \(t\) in the hollow conjugacy model. There is no line
at this level at any twist. Indeed a line would give \(n=2u^3+v^3\)
with rational \(u,v\), so \(5=2u'^3+v'^3\) after division by
\((3D(a))^3\). Clearing denominators in the latter equation yields
\(2b^3+c^3=5d^3\) in primitive integers. Reduction modulo 9 first
forces \(3\mid d\), then \(3\mid b,c\), a contradiction.
Hence the image is a genuine conic.

At \(a=t=0\) this gives
\[
                      98415=4^3+60^3+(-49)^3.
\]
[Dec29FXGridHit.lean](Dec29FXGridHit.lean) checks the polynomial
identity, hit, primitivity, nonvanishing, initial values and the
modulo 9 calculation. The lifting argument and the divisibility
criterion are on paper.

## Why direct descent fails at 135

For the level \(135\), take \(P,R\) unchanged and \(Q=-D/45\).
The output is \((X,Y,Z)/D\). This curve has no rational parameter
giving integral output, despite \(135=(-6)^3+2^3+7^3\).

Write \(4t=a/b\) in lowest terms with \(b>0\), and put
\[
\begin{aligned}
 q&=8b^4D(t)=3a^4+33a^3b+75a^2b^2+134ab^3+72b^4,\\
 p&=8b^6X(t)=-9a^6-36a^5b-99a^4b^2-84a^3b^3\\
 &\hspace{42mm}{}+3a^2b^4+246ab^5+32b^6 .
\end{aligned}
\]
If the output were integral, \(p=xb^2q\) and \(-360b^4=(x+z)q\)
for integers \(x,z\). The first forces \(b\mid9\). If \(3\mid b\)
then \(3\mid q\) but \(p\equiv-9a^6\not\equiv0\bmod27\).
Thus \(b=1\). For \(a\le-9\) or \(a\ge2\) one has \(q>360\),
by expansion about those endpoints. For \(-8\le a\le1\)
direct inspection rules out \(q\mid360,\ q\mid p\) simultaneously.
[Dec29FXGridHit135.lean](Dec29FXGridHit135.lean) checks this
obstruction and the independent integral point.

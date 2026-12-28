# Weighted Eisenstein chords and a positive Pell family

This uses the [chord identity](Dec27GEHesseSwitch.md). All claims
about producing integer triples here are checked in
[Dec27GEHessePell.lean](Dec27GEHessePell.lean).
The construction reaches unbounded levels congruent to three
modulo nine. It does not give a prescribed level in general.

## A moving denominator

Take integers \(A,B,c,h,P,k,x\) with
\[
 A+B=Pc^4,\qquad
 k=Pc(A^2-AB+B^2)-x^3,\qquad kh=3PAB .
\]
Then \(p=Pc^3\) gives
\[
 ((1-ch)x)^3+(hA-p)^3+(hB-p)^3=p^3-2x^3-3k .
\]
For \(c\ne0\) this applies the chord to \(u=A/c,\ v=B/c\)
with multiplier \(ch\). The polynomial identity in Lean covers
\(c=0\) too. The requirement on \(h\) is automatic if \(k=1\).

An example with \(k=1\) and variable denominator is
\[
 P=3,\quad x=3c(c^2-c+1)-1,\quad A=x-c,\quad B=cx+1-c.
\]
Indeed \(A+B\omega=(1+c\omega)(x+\omega)\) for
\(\omega^2+\omega+1=0\), so \(3c(A^2-AB+B^2)=(x+1)(x^2-x+1)\).
Both numerators are coprime to \(c\) as they reduce to \(-1,1\)
respectively. This gives the univariate family of levels
\[
                27c^9-2(3c^3-3c^2+3c-1)^3-3 .
\]

## The residue three modulo nine

For \(k=1\), set \(p=25m,\ x=16m-1,\ c=5\).
The equation \(4(x^3+1)=p^3+3p(A-B)^2/c^2\) is then satisfied
whenever
\[
                  D^2=253m^2-1024m+64,\qquad D=A-B .
\]
Take \(m\equiv20,\ D\equiv12\bmod30\).
The required integers are
\[
 P=m/5,\quad A=(125m+D)/2,\quad B=(125m-D)/2,\quad h=3PAB .
\]
The denominator really occurs since \(5\nmid D\).
The resulting level is
\[
                  n=(25m)^3-2(16m-1)^3-3\equiv3\bmod9.
\]

Write \(J=253m-512\). The Pell equation becomes
\(J^2-253D^2=245952\). Starting at \(m=380,\ D=6012\),
multiply \(J+D\sqrt{253}\) repeatedly by the norm-one unit
\[
 20770525800675050401+1305831768965647560\sqrt{253}
       =(3222617399+202604220\sqrt{253})^2 .
\]
The new value of \(m\) is
\[
 m+82096939923616800J+1305831768965647560D .
\]
Both congruences are preserved. The initial level is \(408085337919\).
The increase in \(m\) and \(n>m\) prove unboundedness. The Lean proof
verifies the recurrence, the two congruences and arbitrarily large
represented levels directly.

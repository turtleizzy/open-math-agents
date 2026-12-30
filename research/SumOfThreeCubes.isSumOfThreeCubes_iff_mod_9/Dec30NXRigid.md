# How a single flag constrains correction of the mark

Use [the isotropic flag notation](Dec30NXFlag.md) and the [primitive
reduction](Dec30NXIndex.md). In particular
\[
 U=QB,\quad V=QC,\quad a=QA,\quad P=A\bar B,\quad M=A\bar C,\quad
 S=a+k,\quad G=V-F(P).
\]
For clarity an **unmarked row** is \(X=(x,d,e)\in\mathbb Z\times E\times
\mathbb Z\), with value \(m(X)=x^3+eQd\) and defect \(E_X=e-F(d)\).
Here \(E=\mathbb Z[\omega]\) and \(F(y+\omega z)=y+z\).
Write
\[
 D(X)=\begin{pmatrix}x&0&\bar d\\d&\omega x&0\\0&e&\bar\omega x\end{pmatrix}.
\]
Fix a primitive isotropic \(v=(A,B,C)\) and \(p\in E\).
We consider integral rows satisfying
\[
              v\times D(X)v=p(\bar A,\bar C,\bar B).              \tag{1}
\]

## Results

Assume \(k\ne0\). For any two rows \(X,Y\) satisfying (1),
\[
 \begin{aligned}
 VY&=VX+(e_X-e_Y)W,\qquad W=(S,-\omega\bar P,-V),\\
 V&\mid (e_X-e_Y)p,\qquad G\mid(E_X-E_Y)p\quad\text{in }E .
 \end{aligned}                                                     \tag{2}
\]
Here \(e_X=e\) denotes the third coordinate, with the same convention
for \(Y\). The first identity holds without primitivity.

If \(G\ne0\), the projection with the same \(v,p\) onto defect zero
is the rational row
\[
                        X+(E_X/G)W.                               \tag{3}
\]
For \(p\ne0\) it cannot be integral when \(0<E_X^2 Qp<G^2\).
Even when the projected row is integral its value may have changed.

If **distinct** integral \(X,Y\) satisfying (1) have the **same value**,
one necessarily has
\[
                     k^4\ \le\ 4(Qp)^2 S .                         \tag{4}
\]
In particular, in the simultaneous range of the flag lift with
\(p\) bounded and \(|A|,|k|\asymp H\), this becomes impossible
as \(H\to\infty\). To use a different integral row at the same level
one has to change the flag or multiplier, or find another range.
These results do not exclude exact solutions of the original problem.

## Proof

Isotropy gives
\[
 C\bar B=\omega S-\bar\omega k,\quad VU=S^2+Sk+k^2,\quad
 S^3=k^3+VQ(P).
\]
Thus \(m(W)=k^3\), its defect is \(-G\), and \(D(W)v=\omega k v\).
Expanding the cross identity gives
\[
 3Sx+Ue+\mathrm{Tr}(Md)=0,\qquad
 Qp=3a x^2+3x([Md]_0-[Md]_1)+VQd+e\mathrm{Tr}(dP).                  \tag{5}
\]
For example the norm formula follows by taking the Hermitian square
of \(D(X)v\) with the last two coordinates interchanged in the pairing.
Its value is \(Qp\) by (1) and isotropy, as can also be checked by multiplying
through by \(U\) and using the square of the third cross component.

If \(p=0\), the second cross component gives
\[
 V(Md)=a\{e C\bar B-(1-\omega)xV\}.
\]
Taking its trace and using (5) gives \(3k(Vx+Se)=0\). Then
\(VX+e W\) has first and third coordinates zero, and (1) with multiplier
zero forces the middle one to vanish too, since \(C\ne0\).
Apply this kernel calculation to \(X-Y\) to get the first part of (2).
It also proves uniqueness in (3). Existence there follows from
\(D(W)v=\omega k v\).

Here is the divisibility argument, with no primality condition on \(k,V\).
Suppose \(g,t\in\mathbb Z\) and every coordinate of \(t W\) is divisible
by \(g\). We claim \(g\mid t p\). First \(g^3\mid(tk)^3\) by the identity
\(S^3=k^3+VQ(P)\), so \(g\mid tk\). Thus after multiplying by \(t\) the
following six elements vanish modulo \(g\),
\[
  QA,\quad QC,\quad A\bar B,\quad B\bar A,\quad C\bar B,\quad B\bar C .
\]
By a Bézout identity for \(\bar A,\bar B,\bar C\), the same is true of
\(AB,AC,BC\). Multiply the three cross components by \(C,A,B\)
respectively. They give the same vanishing for
\(pC\bar A,pA\bar C,pB\bar B\), completing the nine products
\(p\,v_i\bar v_j\). Bézout again gives \(g\mid tp\). Use \(g=V\) and
\(t=e_X-e_Y\) in (2), and take defects there for the assertion involving \(G\).

Finally set \(L=Sx+[Md]_0\). Expansion using (5) gives the cubic pencil
\[
 k\left(m(gX+tW)-g^3m(X)\right)=
 t\left(g^2(3L^2-Qp\,S)+3gt k^2 L+t^2 k^4\right).                  \tag{6}
\]
When \(X\ne Y\) in (2), \(t=e_X-e_Y\ne0\).
If \(m(X)=m(Y)\), use \(g=V\) in (6) and complete the square to get
\[
             4Qp\,S V^2=3(2VL+t k^2)^2+t^2 k^4.
\]
This forces \(S,Qp>0\). The divisibility \(V\mid tp\) gives
\(V^2\le t^2 Qp\). Cancelling \(t^2\) proves (4).

## Lean

The modules have the prefix Dec30NX and namespace ThreeCubesResearch.NX.

* Row and Project give the direction, projection and marked uniqueness.
* Energy proves (5). Turn and Line prove (6) and its ingredients.
* StepDiv and PhaseDiv prove the divisibility lemma.
* Null and Spacing prove (2) for all \(k\ne0\), including \(G=0\).
* Rigid proves the square identity, (4), uniqueness under the strict
  reverse inequality and the small-error obstruction.

The printed axioms of these theorems are among propext,
Classical.choice and Quot.sound. The asymptotic application to the
simultaneous range uses the paper scale argument in the first note.

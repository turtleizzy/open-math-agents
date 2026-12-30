# A quintic gap and infinitely many global classes

On the [toric cubic](Dec30NXToric.md), fix \(n\ne0\) and a negative
ratio \(d/c=u/v\), \(u<0<v\). Use the ordering \(ad<0\).
Suppose two integral points \(P=(a,b,c,d)\) and \(Q=(A,B,C,D)\)
have \(C\ne c,\ |C|\ge|c|\). If
\[
                     \frac{a/c}{A/C}\in\mathbb Q^{\times3},
\]
then
\[
                729(-u)^3 |c|^5 \ \le\ v^9 n^6 |C|.              \tag{1}
\]
The Lean theorem [quintic_gap](Dec30NXTGapMain.lean) uses primitive
points, as in the density theorem.

**Consequence.** In the toric density theorem, we can exclude any
finite list of rational cube classes for \(a/c\).
This still holds with the simultaneous local conditions of the
[degree twelve](Dec30NXDuo.md) or [degree fourteen](Dec30NXFull.md)
theorem. In particular the points satisfying those conditions can
be chosen to have nontrivial global class.
Whether there exists even one point of trivial class on each
admissible nonzero level remains open here.

The [conclusions](Dec30NXTFree.lean) are
`Toric.grid_free`, `Toric.checked_free`, and `Toric.full_free`
in the namespace `ThreeCubesResearch.NX`.
The checks use Lean 4.33.1 with only
`propext`, `Classical.choice`, and `Quot.sound`.

## Proof of the gap

Let \(p=aC,\ q=Ac,\ T=pq>0,\ R=|cC|>0,\ U=(-u)^3,\ V=v^3\).
The conic identities give
\[
              Vab=-Uc^2,\qquad VAB=-UC^2.
\]
Subtracting the two level equations after multiplication by \(C,c\)
respectively gives
\[
           Vn(C-c)T=(p-q)(VT+UR^2).                              \tag{2}
\]
In particular \(p\ne q\).

As \(p/q\) is a cube write \(p=gx^3,\ q=gy^3\) with
\(x,y\) coprime integers, \(g=ip+jq\) for some integers \(i,j\).
Then \(xy>0\) and
\[
 |x^3-y^3|=|x-y|\big((x-y)^2+3xy\big)\ge3xy,\qquad
 (p-q)^6\ge729g^2 T^2.
\]
Expanding \(U^2(ip+jq)^2\), the conic identities show that each term
is divisible by \(aA\). Thus \(T\le U^2g^2R\).
See [cube separation](Dec30NXTGap.lean) and
[cross products](Dec30NXTGapForm.lean).

Raise (2) to the sixth power. Insert the two bounds above and
\((VT+UR^2)^2\ge4VTUR^2\) to find
\[
           46656\,U R^5\le V^3 n^6(C-c)^6 .
\]
Now \(|C-c|\le2|C|\) gives (1).
[Constants and inequalities](Dec30NXTGapScale.lean).

## Excluding a finite list

Fix one conic through a point and fix a nonzero congruence modulus.
There exists a constant \(K\ge1\) such that at **each** point of this
conic we can increase \(|c|\) strictly by a factor at most \(K\) inside
its congruence class.

Indeed, in the notation of the toric density theorem, our conic has
equation \(X^2-\Delta Y^2=N<0\), where \(X=Lc-v^3 n\).
Use one sufficiently large Pell unit \(e+f\sqrt{\Delta}\) preserving
the prescribed congruence. Set \(X'=eX\pm\Delta fY\), choosing the
sign for which \(|X'|\ge|\Delta fY|\).
Since \(|X|<|\Delta Y|\), taking
\(|f|>2|v^3n|+1\) ensures
\(|X'|>|X|+2|v^3n|\), hence \(|c'|>|c|\).
Conversely \(|Y|\le |X|+|N|\) gives an upper bound
\(|c'|\ll |c|\) with a constant independent of the starting point.
[Pell bound](Dec30NXTBound.lean), [affine shift](Dec30NXTBoundScale.lean),
[bounded step](Dec30NXTBoundOrbit.lean).

Given \(m\) excluded classes, first jump to an arbitrarily large
height \(h>v^9n^6 K^m\).
Starting here, make \(m\) of the bounded steps without relabeling.
The \(m+1\) heights all lie in \([h,K^m h]\). At each point order
the first two coordinates to give \(ad<0\). Equation (1) forbids
any class from occurring twice in this interval.
Thus at least one point avoids all the prescribed classes.
[Finite selection](Dec30NXTEscape.lean),
[matching classes](Dec30NXTLabels.lean),
[conic conclusion](Dec30NXTRemove.lean).

Use this on the second of the two conics in the density argument.
For fixed \(s=d/c\), any finite list of forbidden values \(r=d/a\)
can be handled by adding the classes \(s/r\) to the exclusions.
This proves the claimed density.

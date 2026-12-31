# Exact obstructions on the two binary forms at level 12 modulo 27

Take \(w\equiv4\bmod9\), \(H=w+1\), \(V=w^2-w+1\),
\(Q=1-4w-8w^2\). The [two initial points](Dec30CBTurnSeeds.lean) of
the Pell tests have coordinates
\[
 (A,B,C;D)=(H^2,Vw^3,-HV^2;-wHV)
 \quad\text{or}\quad
 (64w^3H^2,-HQ^2,Q;-4wHQ).
\]
Both satisfy \(A+B+C=3w\), \(ABC=D^3\).

**One substitution.** In the given order take integers \(F,G\) with
\[
                  AFG+BF^2+CG^2=3w .
\]
Then \(CG^2\) is never an integer cube for either starting point.
[Theorems first_curve, second_curve and fixed](Dec30VTCurve.lean).

**Two substitutions.** For the first point, even allowing arbitrary
pivot choices, two successive integral substitutions of the displayed
type at level \(3w\) cannot result in a primitive triple of cubes.
[Theorems no_switch and same](Dec30VTChainBlock.lean).

These are pointwise results. For paths of arbitrary length see the
[density-zero obstruction](Dec30VTBan.md). They leave open the
unrestricted representation of \(3w\).

## One substitution

In the first case \(V\) is coprime to \(3wH\) and divides \(B,C\).
Consequently \(V\) is coprime to \(G\). A cube \(-HV^2G^2\) would
force \(V^2\), hence \(V\), to be a cube. But \(V\equiv4\bmod9\).

In the second case \(Q\) is coprime to \(3w\) and divides \(B,C\).
Thus \(QG^2\) a cube would imply \(Q\) a cube. The identity
\((4w+1)^2=3-2Q\) and the next lemma would give \(w=0\).

## A Mordell equation

[RootThree.mordell](Dec30VTMordell.lean) proves
\[
             x^2=2y^3+3\quad\Longrightarrow\quad
             (x,y)=(\pm1,-1) \qquad(x,y\in\mathbb Z).
\]
Let \(q=-y\). Modulo nine one gets \(q\equiv1\bmod3\). Also
\(q\le1\). Suppose \(q\le-2\). Write \(x=1+2b\), \(A=1-b\),
\(B=b\), so \(A^2-3B^2=q^3\).

* For \(L=|q|\), \(K=\lfloor\sqrt{L/2}\rfloor\), apply Dirichlet
  approximation to \(x/L\). This gives \(1\le v\le K\),
  \(u\equiv xv\bmod q\), \((K+1)|u|\le L\). Thus
  \(u^2,3v^2<2L\). Their difference is nonzero and divisible by
  \(q\) because \(x^2\equiv3\bmod q\). It equals \(q\) since
  \(-q\equiv2\bmod3\) cannot be a square modulo three.
  [Short vector](Dec30VTRootLattice.lean).
* Divide \(A+B\sqrt3\) three times by \(u+v\sqrt3\).
  Initially \(A+xB\) is prime to \(q\), as
  \((b+2)(A+xB)+(b+1)q^3=3\).
  At each division, if the old norm is a multiple of \(q\),
  then \(q\mid A-xB\) follows from the coprimality. Both coefficients
  after division are integral, and evaluating the factorization at
  \(\sqrt3=x\bmod q\) preserves the coprimality for the quotient.
  This gives a unit of norm one times \((u+v\sqrt3)^3\).
  [Integral divisions](Dec30VTRootPeel.lean).
* For a unit \(a+b\sqrt3\) of norm one with \(b\ne0\), multiplication
  by one of \(2\pm\sqrt3\) strictly decreases the absolute value of
  its second coefficient. Descending and absorbing cubes and signs,
  the three unit representatives are \(1,2+\sqrt3,2-\sqrt3\).
  In \(A+B=1\), the middle choice gives a multiple of three.
  For the other two choices the equation becomes
  \[
                           i^3+6ij^2-4j^3=1,
  \]
  with \((i,j)=(r+s,s)\) or \((r-s,-s)\) for the adjusted cube
  base \(r+s\sqrt3\). The next calculation forces \(i=1,j=0\)
  and hence \(q=1\), a contradiction.
  [Quadratic units](Dec30VTRootUnit.lean).

## The binary cubic

Use the [cubic order](Dec30VTRing.lean) with
\(\theta^3+6\theta+4=0\), so \(N(i+j\theta)=i^3+6ij^2-4j^3\).
The norm-one elements
\(\alpha=-1-\theta+\theta^2\) and
\(\beta=51-5\theta+8\theta^2\) are inverses.

At the real root \(r\in[-0.63,-0.62]\) one has \(1<\beta(r)<64\).
For a norm-one element \(a+b\theta+c\theta^2\) with real value \(X\),
\[
 4=X\left([2a-rb-(12+r^2)c]^2+(24+3r^2)[b-rc]^2\right).
\]
Thus \(X>0\). Multiplying by a power of \(\beta\) brings it into
\(1/16\le X\le4\). The identity bounds the new coefficients by
\(|c|\le1,\ |b|\le2,\ |a|\le6\).
Checking this box gives only \(1,\alpha\) of norm one, so every
norm-one element is a power of \(\alpha\) or \(\beta\).
[Real reduction](Dec30VTRingEval.lean) and
[finite bounds and classification](Dec30VTRingSmall.lean).

For either generator \(U\) the \(\theta^2\) coefficients of \(U,U^2\)
are nonzero modulo three, and \(U^3=1+3Y\) with the same property
for \(Y\). If the coefficient in \(U^k\) vanishes then \(3\mid k\).
For a power of \(1+3dY\) with \(d\ne0\), divide that coefficient by
\(3d\) and reduce modulo three. The answer is the exponent times
the coefficient in \(Y\), again forcing divisibility by three.
Cubing replaces \(d\) by \(3d\) and \(Y\) by
\(Y+3dY^2+3d^2Y^3\). Descent on the exponent gives \(k=0\).
This proves the [power lemma](Dec30VTRingPower.lean) and
[Unit.thue](Dec30VTRingSmall.lean).

## Changing the pivot

For any ordering \(a,b,c\) of the first seed, take \(a\) as first
pivot and \(b\) as second. The output is
\[
             X=aFGU^2,\quad Y=bF^2UL,\quad Z=cG^2L^2 .
\]
Write \(a=s e r^3\) with \(r\ne0,\ s\mid c^2,\ e\mid b^2\).
Since \(sG\mid X,Z^2\), primitivity implies \(\gcd(sG,Y)=1\).
Also \(eFU^2\mid Y^2\). Thus \(X\) a cube implies \(sG\) a cube.

The sum \(3w\equiv12\bmod27\) forces the three cubes to be one
modulo nine. Hence \(XYZ\equiv X+Y+Z-2\equiv10\bmod27\), so
\(DFGUL\equiv4\bmod9\). Since \(D\equiv1\bmod9\) and
\(DGY=bF(DFGUL)\), one has \(G\equiv4bF\bmod9\).
[Extraction and residues](Dec30VTChain.lean).

Now \((sG)^2\equiv1\bmod9\). In the intermediate level equation
\(aFG+bF^2+cG^2=3w\), substitute \(G=4bF+9j\). Since
\(3\mid a+8bc\) and \(3\nmid F\), reduction modulo 27 yields
\[
          27\mid a(4b)+b+c(4b)^2-3w(s(4b))^2 .
\]
[Elimination](Dec30VTChainGate.lean).
The [six checks](Dec30VTChainBlock.lean) contradict this requirement.

| Order | \(s\) | Residue modulo 27 |
|---|---|---|
| ABC | \(H^2\) | 18 |
| ACB | \(1\) | 9 |
| BAC | \(V\) | 9 |
| BCA | \(1\) | 18 |
| CAB | \(V^2\) | 18 |
| CBA | \(-H\) | 18 |

Repeating the same pivot simply composes the two pairs of parameters
by multiplication. Prepending an identity substitution with a different
pivot then reduces to the excluded case.

The Lean proofs under `ThreeCubesResearch.VT` use only
`propext`, `Classical.choice` and `Quot.sound`.

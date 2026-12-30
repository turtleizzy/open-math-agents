# Individual local cubes at levels congruent to 6 or −6 modulo 27

The [dense local family](Dec30NXLocal.md) can now be obtained
with \(s=1\) also for \(n\equiv\pm6\bmod27\). Thus at every
nonzero admissible level outside \(n\equiv\pm12\bmod27\), there
is a Zariski dense grid of primitive integral points satisfying
\[
    A+B+C=n,\quad ABC=D^3,\quad D\ne0,\qquad
    A,B,C\ \text{each a cube modulo }(3n)^j\ \text{for all }j\ge1.
\]
As before, any finite set of rational cube classes of \(A/C\)
can be excluded. The open step is finding one point with \(A/C\)
a rational cube.

The Lean 4.33.1 theorems are [`Toric.individual_grid` and
`Toric.sharper_local_iff`](Dec30NXJGrid.lean) in namespace
`ThreeCubesResearch.NX`. Only the standard axioms appear in
the dependency reports.

## Extracting a power of two

Use signs to put \(n=3w\), \(w\equiv7\bmod9\), and define
\[
 b=4096,\quad t=-b^2 w,\quad p=-4t,\quad
 q=1+4t-8t^2,\quad h=1-t .
\]
The [first polynomial point](Dec30NXToric.md), reordered and negated,
gives a value of the quadratic form
\[
             N(f,g)=q f^2-q^2 f g+p^3 g^2,\qquad
             N(1,h)=3b^2 w .
\]
The aim is to divide this value by \(b\) twice.

Take the [explicit polynomials](Dec30NXJUnit.lean) \(T,K\) satisfying
\[
       T(T+q^2 K)+q p^3 K^2=27^2 b,\qquad T(0)=b .
\]
Writing \(T=b+tP\) gives \(T(t)=b(1-bwP(t))\).
Since \(t\equiv2\bmod9\), direct substitution gives
\(K(t)\equiv135,\ T(t)\equiv27 b\bmod243\).
Thus \(u=T(t)/(27 b)\) and \(k=K(t)/27\) are integers with
\(u\equiv1,\ k\equiv5\bmod9\), and
\[
               b u(b u+q^2 k)+q p^3 k^2=b.
\]
[Integrality and residues](Dec30NXJData.lean).

A step sends \(f,g\) to \(F,G\) by
\[
        b F=b u f+p^3 k g,\qquad b G=b u g+q k(qg-f).
\]
The displayed determinant gives \(bN(F,G)=N(f,g)\).
If \(bm\) divides both \(p^3\) and \(qg-f\), then \(F,G\) are
integral, congruent to \(u f,u g\bmod m\), and \(m\mid qG-F\).
The step modulo nine is
\[
              (f,g)\longmapsto(f+5g,\ g+20(4g-f)).
\]
[Step calculations](Dec30NXJStep.lean).

Starting with \(1,h\), use \(m=bw\) and then \(m=w\) since
\(b^2 w\mid qh-1\). At the end
\[
   N(F,G)=3w,\qquad F\equiv4,\ G\equiv8\bmod9,\qquad
   729 F\equiv729 G\equiv1\bmod w.
\]
Indeed \(F,G\equiv u^2\bmod w\) and \(27u\equiv1\bmod w\).
[The two steps](Dec30NXJProduce.lean).

## The primitive point

Put
\[
      A=q F^2,\qquad B=p^3 G^2,\qquad C=-q^2 F G,\qquad D=-pq F G.
\]
Their sum and product have the required values. As
\(q\equiv4,\ p\equiv1\bmod9\), all three entries are one modulo
nine and hence are cubes at every power of three.
The values of \(q,729 F,729 G\) equal one modulo \(w\), so
each is a cube at every power of \(w\). Remove the cubed unit
\(729=9^3\), form the products, and use the Chinese remainder
theorem. Moreover \(A\) is prime to \(3w\), proving primitivity.
[Local and primitive assertions](Dec30NXJRow.lean).

Finally \(A\le q<\min(0,3w)\), so \(B+C>0\). Some entry has sign
opposite to \(D\). [Reorder](Dec30NXJSign.lean), restore the
sign of the level, pass to powers of \(3n\), and use the
[conics](Dec30NXToric.md) with the [finite exclusion](Dec30NXTGap.md).

## Finding the polynomials

This description is on paper. The determinant identity at the
start is verified directly with the resulting integral coefficients.

For \(\Delta=q(q^3-4p^3)\), let \(a,c\) be a polynomial continued
fraction convergent to \(\sqrt\Delta\) with norm \(768\).
Use the square of \(a+c\sqrt\Delta\) divided by \(768\) as a
norm-one unit. In terms of this choice the coefficients are
\[
                T=27\left(\frac{a(a-q^2c)}6-64\right),\qquad
                K=9ac.
\]
For a reproducible choice, in ascending powers of \(t\) the
coefficients of \(3a,3c\) are
\[
\begin{aligned}
 &(91,0,0,4736,-35520,227328,-921600,2457600,-4485120,\\
 &\hspace{50pt}5373952,-3932160,1572864,-262144),\\
 &(-37,296,-2368,9664,-25472,42496,-40960,20480,-4096).
\end{aligned}
\]
At \(t=0\) the two eigenvalues of the norm-one unit are \(27/64\)
and \(64/27\). This accounts for choosing \(b=64^2\) and
balancing the powers of two by making the original input \(-b^2 w\).

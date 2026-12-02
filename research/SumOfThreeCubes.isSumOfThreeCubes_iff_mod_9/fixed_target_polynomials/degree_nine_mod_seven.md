# A local degree bound for fixed-target polynomial families

**Theorem.** Suppose that an integer $n$ is congruent to $3$ or $-3$ modulo 7. A nonconstant polynomial triple over $\mathbb Q_7$ with cube sum $n$ and at least one specialization in $\mathbb Z_7^3$ has maximum coordinate degree at least 12. In particular the same bound holds for rational polynomial families containing a rationally parametrized integral point. Their polynomial coefficients can have arbitrary denominators. The theorem permits individual integral triples, for instance $(1,1,1)$ at $n=3$.

## Passage to the residue field

Translate a parameter giving integral values to zero. Write the three resulting polynomials as $\sum_i c_{ji}t^i$, and normalize the valuation by $v(7)=1$. Form the rational number
\[
r=\max_{i>0,\,c_{ji}\ne0}-v(c_{ji})/i.
\]
Write $r=a/b$ with $b>0$. Adjoin a root $\pi$ of $X^b-7$, a totally ramified extension with residue field $\mathbb F_7$, and replace $t$ by $\pi^a t$. Each coefficient is integral. A nonconstant coefficient attaining the maximum is a unit. Thus reduction gives a nonconstant polynomial identity over $\mathbb F_7$ of at most the original degree, with cube sum $\bar n$.

## Finite-field degree profiles

Suppose $x^3+y^3+z^3=m$ in $\mathbb F_7[t]$ with $m\in\{3,4\}$. The cubes in $\mathbb F_7$ are $0,1,-1$, so the leading coefficients of the coordinates of maximal degree have exactly two nonzero cubes and those cancel. Permute the coordinates, and multiply one coordinate by a cube root of unity, so that $x,y$ have opposite leading coefficients and $z$ has lower degree. Set $f=x+y,\ g=x-y$, obtaining
\[
f^3+3fg^2+4z^3=4m.
\]
If $f=0$, then $z^3=m$ is impossible. If $f$ is a nonzero constant, $4m-f^3\ne0$ because $m$ is not twice a cube. The equation $3fg^2+4z^3=4m-f^3$ defines an affine open of a smooth genus-one curve. A nonconstant polynomial solution would embed its function field in $\mathbb F_7(t)$, contrary to Lüroth's theorem, also in positive characteristic.

For nonconstant $f$, put $A=\deg g,\ B=\deg z,\ C=\deg f$. Since $C<A$, cancellation of $3fg^2$ forces $C+2A=3B$ and $C<B<A$. Every irreducible factor of $f$ has degree divisible by 3. Indeed its residue field contains a cube root of $m$, and $X^3-m$ is irreducible. Consequently $3\mid C$ and $3\mid A$. For $A\le11$ the only possibilities $(A,B,C)$ are $(6,5,3),(9,7,3),(9,8,6)$.

Scale all outputs to make $f$ monic, multiplying the target by a nonzero cube, which only interchanges $3,4$. Translate the parameter to remove the coefficient of $t^{C-1}$, possible since $7\nmid C$.

## Exact finite computation

The C++ verifier enumerates all $7^{C-1}$ monic centered polynomials $f$ of each degree. It may discard $f$ with a rational root because $z^3=m\bmod f$ implies that $m$ would be a cube in $\mathbb F_7$. Put $R=\mathbb F_7[t]/(f)$. For $h=z\bmod f$, the identity $h^3=m$ implies $h^7=m^2h$. The verifier row reduces the linear map $v\mapsto v^7-m^2v$ over $\mathbb F_7$, enumerates its kernel, and tests $h^3=m$ directly. This also covers nonreduced $R$.

For each retained $h$, write $z=h+fq$, with $\deg q=B-C$ and leading coefficient $e$. The leading terms require $3u^2+4e^3=0$, where $u$ is the leading coefficient of $g$. For each admissible $e$ take one sign of $u$ and enumerate all lower coefficients of $q$. Test at the seven residue-field elements whether $(4(m-z^3)/f-f^2)/3$ is a square. For each survivor, polynomial division produces the candidate polynomial square. Its coefficients in degrees $2A-1$ down to $A$ uniquely determine the remaining coefficients of $g$, since $2u\ne0$. Multiply out $g^2$ and compare every coefficient.

| $m$ | $(A,B,C)$ | Pairs $(f,h)$ | Candidates $z$ | Surviving seven evaluations | Exact hits |
|---:|:---:|---:|---:|---:|---:|
| 3 | (6,5,3) | 48 | 7,056 | 18 | 0 |
| 3 | (9,7,3) | 48 | 345,744 | 864 | 0 |
| 3 | (9,8,6) | 16,416 | 2,413,152 | 6,786 | 0 |
| 4 | (6,5,3) | 48 | 7,056 | 18 | 0 |
| 4 | (9,7,3) | 48 | 345,744 | 864 | 0 |
| 4 | (9,8,6) | 16,416 | 2,413,152 | 6,408 | 0 |

The same computation for $m=2,5$ finds zero hits in all three nonconstant-$f$ profiles. Those residues are twice cubes, so their constant-$f$ case permits polynomial identities of smaller degree. As a cross-check, direct enumeration of $h$ for cubic $f$ and a separate norm parametrization for sextic $f$ gave the same vanishing. The computation and local theorem here are external to Lean. Reproduce all twelve rows by compiling the linked source with a C++17 compiler at optimization level 2, then running the resulting executable without arguments. [Finite-field verifier](verify_degree_nine_mod_seven.cpp)

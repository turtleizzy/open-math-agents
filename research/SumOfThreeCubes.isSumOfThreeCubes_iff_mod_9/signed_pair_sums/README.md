# Integral triples with a prescribed pair sum

For every hypothetical integral solution of $x^3+y^3+z^3=114$, each of $|x+y|,|y+z|,|z+x|$ exceeds 2,000. The bound applies even when any individual coordinate is arbitrarily large. An exhaustive congruence sieve leaves 422 signed pair sums. The quadratic ideal descent below handles all 422, with 132 binary cubics reaching the complete Thue solver. The computation uses PARI's certified class groups, units and Thue solver. Lean separately checks the initial norm identity. [Lean source](../PairSumResolvent114.lean)

Run `python3 verify.py --height 2000` in this directory with Python, SymPy and PARI/GP. The option `--gp` specifies the GP binary and `--start` selects the exclusive lower bound on the absolute pair sum. The replay recovers 15 planted triples at other targets. For example, at target 99 and pair sum 5 it also recovers $(3757419,-3757414,-59606)$. It resolves the signed cases $(n,d)=(579,29),(579,-34),(975,-22)$ left over in Booker's 2019 fixed-pair-sum calculation. None of these three require a final Thue solve. [Booker, §2](https://doi.org/10.1007/s40993-019-0162-1)

## Descent

Set $d=x+y$, $Y=3d(x-y)$, $L=3d(4n-d^3)$, and $c=-12d$. Then $Y^2-L=cz^3$. The outer sieve records the possible $d$ modulo several small prime powers and uses $z^3\equiv n\pmod d$. At $n=114$, the case $d=0$ would require $z^3=114$. All surviving values of $L$ are nonzero nonsquares.

Write $L=D t^2$ with $D$ squarefree, and put $\alpha=Y+t\sqrt D$ in the maximal order of $K=\mathbb Q(\sqrt D)$. Its norm is $cz^3$. A prime ideal dividing both $\alpha$ and its conjugate divides $2t\sqrt D$. Away from $2tDc$ the exponents in $(\alpha)$ are therefore multiples of three. For each prime $q$ on this finite support the program enumerates all residual exponents modulo three. At a single prime above $q$ of residue degree $f$, the exponent is $f v_q(c)\bmod 3$ because $f\in\{1,2\}$ is its own inverse modulo three. At a split prime their sum is $v_q(c)\bmod 3$. Both exponents can be positive only if $q\mid2t$.

This gives $(\alpha)=J U^3$ with integral ideals $J,U$. For each possible $J$ enumerate all ideal classes $[I]$ satisfying $[I]^3=[J]^{-1}$. Choose an integral representative $I$. Then $JI^3=(\beta)$ and $U=(\gamma)I$ for some $\gamma\in I^{-1}$. Consequently $\alpha=\epsilon\beta\gamma^3$, where $\epsilon$ ranges over the unit group modulo cubes. The program calls `bnfcertify` for every field.

In a lattice basis of $I^{-1}$ write $\gamma=u e_1+v e_2$. Its two coefficients are arbitrary integers. Equating the coefficient of $\sqrt D$ in $\epsilon\beta\gamma^3$ to $t$ gives a binary cubic equation. The code clears denominators, handles content, checks the discriminant and applies local tests. When $p^3$ does not divide the right-hand side, at least one of $u,v$ must be a unit modulo $p$. The two affine charts used by the test cover exactly those projective directions. Remaining equations use `thueinit(form,1)` and `thue`. Each candidate gives $Y$ and an exact cube test for $z$, followed by the parity and divisibility tests that recover $x,y$. Every emitted triple is substituted into the original equation. [PARI reference for number fields and Thue equations](https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html)

For real quadratic fields the replay balances $|\sigma(\beta)|^{2/3}$ times each squared real embedding in its lattice reduction. It checks the resulting integral change of basis has determinant of absolute value one before using it. All coefficient and solution checks after the change are exact.

## Prime factors of the cofactor

For $q$ the signed squarefree part of $d^3-456$, write $d^3-456=q w^2$. Every prime dividing $q$ admits a cube root of 456, and $q\equiv1\pmod3$ because $d\equiv1\pmod3$. To test a finite set of allowed prime factors, enumerate the signed products $q$ and solve
$$
(qw)^2-(-456q)=qd^3
$$
by the same complete quadratic norm calculation. Here $-456q$ is a nonzero nonsquare because its valuation at three is one. The surviving $d$ are then tested in the full pair-sum equation. This treats arbitrary $d$ and $w$.

With prime factors at most 19 there are 128 signed products. The candidate pair sums before the original congruence sieve are $-38,-14,-8,1,4,10,16,22$. The sieve leaves $-38,1,10$, and all three complete pair-sum calculations return no representations. Thus each of the three integers $d^3-456$ has a prime greater than 19 to an odd exponent. Since $\gcd(d,d^3-456)\mid456$, this prime ramifies in the quadratic field attached to that pair. Run `python3 smooth_cofactors.py --bound 19` to reproduce the calculation. [Quadratic-field consequences](resolvents.md)

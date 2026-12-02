# Searching for an integer solution with two close coordinates

The exact search for $n=114$ found no integer triple with $|y-z|\le180$ and $|x|\le10^{300}$. Any permutation of the coordinates is permitted. This restricts one real shape and supplies no exclusion for larger pair differences. The calculation used one CPU, two modular filters, and 581 continued-fraction intervals. It visited 613,990,313 lattice candidates padded at interval boundaries; 1,116 signed candidates reached the exact-integer checks. The search itself is executable arithmetic outside Lean. [Python driver](search.py) · [Modular filter](strip.c) · [Lean-checked square and parity equivalence](../FlexPlaneDivisors.lean)

Set $s=y+z$, $t=y-z$ and $w=-x$. Choose a global sign so $s>0$, writing $h=\pm n$ after this sign change. The case $s=0$ would make $n$ a cube. The identity to solve is
$$s^3+3st^2-4w^3=4h,\qquad s\equiv t\pmod2.$$
When $w\le0$, both $4|w|^3$ and $s^3$ are at most $4|n|$. These finitely many values are checked directly. For $w\ge1$, let $\alpha=\sqrt[3]4$ and suppose $|t|\le T$. Factoring the difference of cubes gives
$$
w|s-\alpha w|=\frac{w|4h-3st^2|}{s^2+\alpha sw+\alpha^2w^2}
\le\frac{4|n|}{\alpha^2}+\frac{3T^2}{\alpha}
\le K,\qquad K=\lceil16|n|/9\rceil+2T^2.
$$
This estimate uses $\alpha>3/2$ and does not require coprimality of $s,w$.

For the consecutive convergents $p'/q',p/q,p_+/q_+$ with $q\le w<q_+$, write $(s,w)=a(p,q)+b(p',q')$. The determinant has absolute value one, so $a,b$ are integers. Since $|q\alpha-p|<1/q_+$,
$$
 |b|=|s q-wp|< Kq/w+1\le K+1.
$$
Writing $c$ for the next partial quotient and $r=q'/q$, the coefficient $a$ therefore satisfies $1\le a+br<c+r$. For $|b|\ge2$ it also satisfies $a+br<K/(|b|-1)$. The C enumerator uses $r$ rounded down to the nearest multiple of $2^{-40}$ and pads endpoints by at least two. Its parameter restriction $K<2^{21}$ makes the rounding error of $br$ less than $2^{-19}$ and keeps the signed integer products within 64 bits. The Python driver reconstructs $s,w$ exactly after filtering and enforces the original bounds. The two rational endpoints enclosing $\alpha$ must produce the same continued-fraction quotients through the search bound. Their enclosure uses an exact integer cube root and exact cubes.

The moduli 65,521 and 65,519 are prime, as the driver checks by trial division. When $s$ is nonzero modulo one of them, the code checks whether $(4h+4w^3-s^3)/(3s)$ is a square of one of $0,\dots,T$ modulo that prime. When $s$ vanishes, it checks the original equation without division. For $n\equiv3,6\pmod9$ every integral solution has its three coordinates equal modulo three, so it suffices to try multiples of three for $t$. The remaining candidates are checked over the integers with `isqrt`, the parity test and the original cube-sum equality. To repeat the search run `python3 search.py 114 180 300`.

As an independent small-bound test, direct enumeration of $s$ and $t$ through $0< s\le2020$, $|t|\le18$ and $|w|\le1000$ gave the same full lists on the targets $3,6,12,15,30,39,42,51,74,114,390$. Among the recovered triples were $(-265,-262,332)$ for 15, $(-58,-43,65)$ for 6 and $(-11,7,10)$ for 12.

# A represented multiple on the square-root scale

For **every nonzero integer** \(n\), there are integers \(x,y,z,t\) satisfying
\[
 x^3+y^3+z^3=nt,\qquad
 1\le t\le648\sqrt{|n|},\qquad
 \max(|x|,|y|,|z|)\le6\sqrt{|n|}.
\]
The theorem [ThreeCubesResearch.Global63.small_multiple](Dec26Global63Small.lean) is checked on the project toolchain. It has no external arithmetic conjecture as a premise. The multiplier can introduce prime factors or change the residue class. In particular the proof does not force \(t=1\), even when \(n\equiv\pm3\bmod9\).

It suffices to find a triple of the stated size with **nonzero** sum divisible by \(N=|n|\). Its sign can be reversed and the multiplier bound follows from \(3\cdot6^3=648\). If \(N=p^2M\), scale the triple for \(M\) by \(p\), which multiplies its multiplier by \(p\). Hence we may assume \(N\) is squarefree. For \(N\le36\) take \((N,0,0)\).

We use the following pigeonhole argument. For any additive map from \(\mathbb Z^2\) to an abelian group of cardinality \(N\), the kernel contains a nonzero vector with both entries of absolute value at most \(\sqrt N\). Indeed there are more than \(N\) pairs of integers in \([0,\sqrt N]^2\). Subtract a pair with equal images.

## A large prime divisor

Suppose \(N=mp\) with \(p>\sqrt N\) prime. Since \(p>3\), there exists \(r\bmod p\) satisfying at least one equation
\[
 1+3r^2=0,\qquad 5+3r^2=0,\qquad -5+81r^2=0.
\]
In fact, if neither \(-3\) nor \(5\) is a square, their product \(-15\) is. If a square root of \(-3,-15,5\) is taken, divide it respectively by \(3,3,9\) to get \(r\).

Apply the pigeonhole argument to
\[
       (u,v)\longmapsto (u\bmod m,\ v-ru\bmod p).
\]
The resulting pair has \(u\ne0\), since otherwise \(p\mid v\) with \(|v|<p\). The following three choices, in order, have sum of cubes equal to \(2u\) times the last column.

| \(x\) | \(y\) | \(z\) | Remaining factor |
| --- | --- | --- | --- |
| \(u+v\) | \(u-v\) | \(0\) | \(u^2+3v^2\) |
| \(u+v\) | \(u-v\) | \(2u\) | \(5u^2+3v^2\) |
| \(3(u+v)\) | \(3(u-v)\) | \(-4u\) | \(-5u^2+81v^2\) |

The remaining factor is divisible by \(p\). The first two are positive and the last cannot vanish since \(5\) is not a rational square. Also \(m\mid u\). This gives the required triple.

## All prime divisors small

Take the largest divisor \(a\) of \(N\) at most \(\sqrt N\) and any prime factor \(c\) of \(N/a\). Write \(N=abc\). We have \(ac>\sqrt N\) by maximality and hence \(b<\sqrt N\). Both \(a,c\) are strictly below \(\sqrt N\), since \(N>1\) is squarefree.

Apply the pigeonhole argument to
\[
      (x,y)\longmapsto (x\bmod a,\ y\bmod b,\ x+y\bmod c).
\]
No one of \(x,y,x+y\) can vanish. Otherwise a nonzero entry of the pair would be divisible by the product of two of the three pairwise coprime factors, which exceeds \(\sqrt N\). Now
\[
         x^3+y^3+(-x-y)^3=-3xy(x+y)
\]
is nonzero and divisible by \(N\), as required.

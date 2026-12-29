# One cube plus a norm, with an exact divisor test

For every $n\in\mathbb Z$ and every bound $B\in\mathbb Z$ there are
$x,y,z\in\mathbb Z$ satisfying
$$
              n=z^3+x^2-xy+y^2,\qquad z<B.
$$
This has no exclusions at three. The stronger condition below, where
one Eisenstein divisor must have a prescribed coordinate sum, is
equivalent to representation by three integer cubes. The proofs here
are in Lean, in the namespace ThreeCubesResearch.CubeNorm.

## The identity

Use $E=\mathbb Z[\omega]$, $\omega^2+\omega+1=0$,
$Q(a+\omega b)=a^2-ab+b^2$ and $F(a+\omega b)=a+b$.
For any integers $u,v,w,k$ put
$$
\begin{aligned}
 N&=u^3+v^3-3u^2v+3(u-v)w+3k,\\
 T&=uv+\omega w,\qquad P=u+\omega(u-v),\\
 Z&=k(u+v)-Q(T),\\
 C&=(Z+kP)T-k^2(2+\omega).
\end{aligned}
$$
The [polynomial identity](Dec29CubeNormLift.lean) is
$$
                        Nk^3=Z^3+Q(C).
$$
Choose $k=1$ and $u=v+1$. The equation for $n$ becomes
$n=4-3v^2-v^3+3w$. Any $v\equiv1-n\bmod3$ gives an integral $w$.
One may take $v=-1,0,1$ according to the residue. Alternatively, for
$v$ large and positive, $Z=2v+1-Q(T)$ tends to minus infinity since
$4Q(T)\ge3v^2(v+1)^2$. [Every](Dec29CubeNormEvery.lean)
proves both versions.

## Exact test at a signed level

Choose $u,v,w,k$ with $N=n$, $k\ne0$. Seek $e\in E$, $e\ne0$,
such that
$$
                 k\bar e\mid C,\qquad F(Ce)=Q(e)^2. \tag{1}
$$
The existence of all five inputs is
[equivalent](Dec29CubeNormCriterion.lean) to the three-cubes
predicate. In particular the proof of one cube plus a norm alone
leaves (1) open. The equivalence allows $k$ of either sign.

To recover a triple put $C=k\bar e X$. The last test is precisely
$kF(X)=Q(e)$. Therefore
$$
        Q(C)=k^3 F(X)Q(X)=k^3(X_0^3+X_1^3).
$$
The identity implies $k^3\mid Z^3$, hence $k\mid Z$.
The three coordinates are $X_0,X_1,Z/k$.
[Factor](Dec29CubeNormFactor.lean) proves this without assuming
any divisibility of $Z$.

Conversely given $n=x^3+y^3+z^3$ take
$$
 u=x+y,\quad v=z,\quad w=u(z-y),\quad
 k=uQ(z+\omega y),\quad e=u(z+\omega y).
$$
[Inverse](Dec29CubeNormInverse.lean) gives $N=n$, $Z=kz$ and
$C=k\bar e(y+\omega x)$. For noncube $n$, $k\ne0$ automatically.
For $n=a^3$ with $a\ne0$ use $(0,a,0)$, and for zero use $(1,0,-1)$.

## Two finite divisor searches per pair

For noncube $n$ it suffices to take $u\ne v$. Indeed we can permute
the input triple to arrange $x+y\ne z$, since the three possible
equalities together would force a zero triple. For each fixed pair
$u,v$ the following steps are exhaustive.

1. Set $G=n-(v+\omega u)^3$. Enumerate nonzero signed $k$ such that
   $9k\mid Q(G)$. Compute $w$ from the linear equation $N=n$,
   keeping only exact integer quotients.
2. Compute $C$. Enumerate $e\ne0$ with $k^2Q(e)\mid Q(C)$ and check
   (1). Both norms $Q(G),Q(C)$ used for enumeration are positive.

See [Screen](Dec29CubeNormScreen.lean) for positivity and bounds,
and [Rows](Dec29CubeNormRows.lean) for the off-diagonal equivalence.
There is no bound here on the pair $u,v$.

For the first divisor test use $Q(T)=kr$, which follows at any
success from $k\mid Z$. Put $b=u-v$ and
$$
          w'=uv-w-br,\qquad k'=k+b(2w-uv)+b^2r.
$$
Then $G=3(k+bw+\omega buv)$ gives $Q(G)=9kk'$.
This [involution](Dec29CubeNormSwap.lean) keeps $N$ fixed, and
$Q(uv+\omega w')=k'r$ so the third coordinate is unchanged.
On the displayed inverse construction it exchanges $x,y$.
The second divisor test follows by taking the norm in (1).

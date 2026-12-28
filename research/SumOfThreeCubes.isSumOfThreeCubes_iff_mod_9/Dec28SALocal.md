# Prescribing the error at a split factor

Use [the integral row criterion and its notation](Dec28SABranch.md). The namespace for the Lean results is `ThreeCubesResearch.CubicBalance.SkewAlgebra`. Importing [`Dec28SAUniversal`](Dec28SAUniversal.lean) gives the two main theorems.

* `Supply.universal_classes` holds at every nonzero integer level $n$. One can choose an arbitrarily large prime $p\equiv1\pmod3$. For any $e\ge1$ there are arbitrarily large charts with $v_p(v)=e$ and a fixed progression of integral rows on which the error $d-\ell(V)$ permutes the classes modulo $p^m$ for every $m\ge0$. The chart and progression are chosen before $m$.
* `Supply.universal_orders` gives independently prescribed positive orders $e,m$ for arbitrarily large $Y$. With this same choice of prime one has integers $Y,X,Z,d$ satisfying
$$Y^3-n=d(X^2-XZ+Z^2),$$
$$v_p(Y^3-n)=v_p(X^2-XZ+Z^2)=e,\qquad v_p(d-X-Z)=m,$$
$$v_p(Y^3-X^3-Z^3-n)=e+m.$$
In Lean, `ExactOrder p m x` means $p^m\mid x$ and $p^{m+1}\nmid x$. The second theorem gives nonzero errors of exact order. It does not give integer equality.

## How the error changes

Start with any row on a normalized chart. The Eisenstein multiplier $M$ may be arbitrary. Let $b\mid v$ and $\gcd(b,r)=1$. Put $s=\ell(M)$, $Z=M_{\rm re}-M_{\rm im}$, $Q=D^3N(M)$, $V=E+JI$ and $\varepsilon=d-\ell(MV)$. The [shifted residue theorem](Dec28SAShift.lean) gives $b\mid C+r^2$, $b\mid DY+C$, $b\mid N(V)$ and $\gcd(b,Qd)=1$. The choice of the norm factor is determined by the line
$$GE+9krI\equiv0\pmod b.$$
Indeed, [`Params.line_identity`](Dec28SANull.lean) gives
$$GE+9krI=G(1+3C^3j^2)-27ku j(C^2j-r),$$
and the factor vanishes modulo $b$ by the congruences for $S=qG-3C$ and $C^2j-r$.

For any integer $i$ put $h=Qi$ and $r'=r+uv^2 h$. The [lift formulas](Dec28SALift.lean) give $j'=j+vL$ where
$$L=3h(C+3r^2+3r(r'-r)+(r'-r)^2).$$
The integer row is preserved with the same multiplier $M$. In particular $I'\equiv I-54C^4h\pmod b$. This linear coefficient is invertible in the variable $i$. [`Params.steer`](Dec28SASteer.lean) realizes every point of the line modulo $b$, including the point $(0,0)$.

The [stronger displacement calculation](Dec28SAJet.lean) holds modulo $bh$. It gives $I'\equiv I-54C^4h$ and $GE'+9kr'I'\equiv GE+9krI$ there. Write
$$B=3GZ-9krs,\qquad A_*=54 C^4 Q B.$$
Then
$$B(3GZ+9krs)\equiv12G^2N(M)\pmod b,$$
so both $B$ and $A_*$ are units modulo $b$. [`Params.displace`](Dec28SADisplace.lean) now gives the exact congruences
$$d'\equiv d\pmod{bi},\qquad G\varepsilon'\equiv G\varepsilon+A_* i\pmod{bi}.$$
This supplies the next digit of any target by solving one linear congruence. [`Params.powers` and `Params.local_return`](Dec28SAPowers.lean) iterate the construction for composite $b$ as well.

For fixed $r$ the row is uniquely determined by its multiplier whenever it exists. Write $\varepsilon_i$ for the error in the row at $r+uv^2Qi$. Applying the displacement calculation at index $i$ with increment $j-i$ shows that $G(\varepsilon_j-\varepsilon_i)$ is $j-i$ times a unit modulo $b$. Thus [`Params.isometry` and `Params.local_class`](Dec28SAIsometry.lean) give
$$\varepsilon_i\equiv\varepsilon_j\pmod{b^m}\quad\Longleftrightarrow\quad i\equiv j\pmod{b^m}$$
and exactly one index class for each target class.

## Obtaining the primes and charts

Set $F_n(k)=k^6+88nk^3-8n^2=g^3v$. We need a root modulo a large split prime before choosing $k$. Write $F_n(t+J)=R+JI$, where $J^2=-3$. With $A=t^3-9t$ and $B=3t^2-3$ these components are
$$R=A^2-3B^2+88nA-8n^2,\qquad I=2B(A+44n).$$
The [elementary prime-divisor argument](Dec28SASchur.lean) chooses $t$ large and divisible by $N(0)P!$ for $N(t)=R^2+3I^2$. Then $N(t)/N(0)>1$ is congruent to one modulo $P!$ and supplies a prime divisor $p>P$.

For $p>3$, a common zero of $R,I$ modulo $p$ would force $p$ to divide one of
$$(8-n^2)^2-(88n)^2,\qquad (856n^2-64)^2+72n^2(48-72n^2)^2.$$
[Both integers are nonzero](Dec28SARes.lean), by considering $B=0$ and $A+44n=0$ separately. Taking $P$ sufficiently large makes $I$ invertible modulo $p$. Thus $j=-R/I$ satisfies $j^2=-3$ and $F_n(t+j)=0$ modulo $p$. [`Supply.prime_supply`](Dec28SASupply.lean) concludes $p\equiv1\pmod3$ with the required root.

For $p\nmid 6n$ this root is simple, and both $k^3-n$ and $k^3+8n$ are units there. [`Supply.Source.prescribe`](Dec28SATarget.lean) lifts the root to prescribe $F_n(k)$ modulo arbitrary powers of $p$ with values divisible by $p$. [The existing base-prescription theorem](Dec27CRTarget.lean) then gives arbitrarily large $k$ in this class with $k^3-n$ wholly split. In [`Supply.Source.valuation`](Dec28SAValuation.lean) the prescribed value is $g^3p^e a$ modulo $p^{2e}$. Taking $a=1$ makes $p^e$ an exact factor of $v$. The [integral classification](Dec28SAChoice.lean) yields a starting row with $M=1$, $\gcd(p,r)=1$ and reduced denominator $u_0p^e$ for $3r/A$.

## Exact order of the norm

There is an additional test for higher divisibility. Write $v=bt$ with $\gcd(b,r)=1$ and take any $a\mid b$ with $\gcd(a,t)=1$. Then [`Params.high_iff`](Dec28SAExtra.lean) proves
$$ab\mid Y^3-n\quad\Longleftrightarrow\quad a\mid\ell(MV).$$
To see the forward implication, move to a second row where $V'\equiv0\pmod b$. There $b^2\mid Y'^3-n$. If $ab\mid Y^3-n$, cancellation in the difference of cubes gives $DY\equiv DY'\pmod{ab}$ since $DY\equiv DY'\equiv-C\pmod b$. Next cancel the difference of squares in $DY=C+3(C^2j-r)^2$. The [difference argument](Dec28SADifference.lean) then forces $a\mid h$, hence $a\mid i$. The projected coordinates agree modulo $a$. Conversely the projection congruence implies $a\mid i$ by the error comparison, so $Y\equiv Y'\pmod{ab}$.

Take $b=p^e$ and $a=p$. If $d\equiv\ell(MV)\pmod p$, the unit $d$ ensures that $p^{e+1}\nmid Y^3-n$. To obtain error order exactly $m\ge1$, choose target $p^m$ at precision $p^{m+1}$. The [orders calculation](Dec28SAOrders.lean) uses $Y>k/8$ and the identity
$$Y^3-X^3-Z^3-n=(d-X-Z)(X^2-XZ+Z^2)$$
to finish the [universal theorem](Dec28SAUniversal.lean).

## Scope

All modules compile with only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Arbitrarily high precision is attained by changing the integer parameter. Even a compatible sequence of index classes need not come from one ordinary integer. The construction also works for levels congruent to $4$ or $5$ modulo nine. A global proof would have to address exactly this distinction.

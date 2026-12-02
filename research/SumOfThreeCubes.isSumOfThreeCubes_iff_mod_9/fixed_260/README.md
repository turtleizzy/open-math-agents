# Rational companions of the fixed integer 260

On the equation \(x^3+y^3+260^3=114\), any 110 prescribed primes can simultaneously be avoided in the common denominator of the rational companions \(x,y\). No pair on this fiber has denominator one. Both assertions have been checked by Lean with only the standard mathematical axioms. [Lean statements](../Fixed260Avoidance.lean) · [Arithmetic certificate and finite-set argument](../Fixed260Groups.lean)

Put \(D=114-260^3=-17\,575\,886\). Two rational pairs with sum of cubes \(D\) are

\[
P=(379537285799,-380147668081)/246795763,\qquad
Q=(1990673378967049,-2072151266446231)/3857441872113.
\]

The 111 pairs in the certificate are combinations \(mP+nQ\) on the Fermat cubic with origin \([1:-1:0]\). Lean constructs triples in projective integer coordinates, divides out their common gcd, and checks the cube identity and positivity of the denominator for each resulting triple. For each denominator it checks coprimality to the product of all earlier denominators. Each prime can therefore exclude at most one pair. PARI independently constructs the same points through the short Weierstrass model \(Y^2=X^3-432D^2\). It also checks that the denominator of \(P+12Q\) has no prime factor below 1,200,000. [Independent PARI verifier](verify.gp)

For integral companions, \(s=-(x+y)>0\) divides \(17\,575\,886\), and \(s(s^2+3(x-y)^2)=70\,303\,544\). Thus \(s<414\). The only positive divisors in this interval are 1 and 2. The first fails modulo 3. The second requires \((x-y)^2=11\,717\,256\), strictly between \(3423^2\) and \(3424^2\).

## Reduction at the original denominator primes

The isogeny to \(E'\colon V^2+DV=U^3\) is given by \((U,V)=(-xy,-x^3)\). It maps the rational flex at infinity to the identity. At a prime dividing a reduced denominator, both \(x,y\) have the same negative valuation, so the image reduces to the identity. Integral coordinates give a finite reduction. These statements follow directly from the valuations and are valid at every good prime used here.

The denominator of \(P\) is \(79\cdot3123997\). The reductions of the image of \(Q\) at these primes have orders 14 and \(260092=4\cdot7^2\cdot1327\), respectively. At 647 the image of \(Q\) reduces to the identity and the image of \(P\) has order 216. These reductions prove that \(P,Q\) are independent. Any integral relation forces its two coefficients to be even by the checks at 79 and 647. Rational two-torsion on \(E'\) would require \(U^3=-D^2/4\), impossible by the valuation at 619. Dividing a nonzero relation by 2 repeatedly gives a contradiction.

For any finite set \(S\) of good primes at which \(7\nmid\#E'(\mathbf F_q)\), set \(k=\prod_{q\in S}\#E'(\mathbf F_q)\). The point \(P+kQ\) is integral at every prime of \(S\), and also at 79 and 3123997. At a prime of \(S\) its image equals the nonidentity reduction of \(P\). At an original denominator prime its image equals \(kQ\) and has nontrivial 7-primary component. This includes all good primes \(q\equiv2\pmod3\) with \(q\not\equiv-1\pmod7\), since cubing permutes \(\mathbf F_q\), and hence \(\#E'(\mathbf F_q)=q+1\). These group-theoretic arguments accompany the computational certificate and are outside the two Lean statements.

## The minimum number of distinct denominator primes is two

Every rational companion pair on this fiber has at least two different primes in its exact common denominator. The displayed point $P$ attains two. This uses a complete PARI Thue calculation in addition to the Lean results above. [Replay](prime_powers.py)

Negate the two companions and write them as $a/D,b/D$ with $\gcd(a,b,D)=1$. Put $m=17\,575\,886=2\cdot619\cdot14197$, $s=a+b$ and $Q=a^2-ab+b^2$. Then $sQ=mD^3$, $s>0$, and $\gcd(a,b)=1$ by squarefreeness. In particular $a,b$ are odd. Suppose $D=p^k$ with $k>0$.

* If $p\mid s$, then $Q=s^2-3ab$ is a $p$-adic unit for $p\ne3$. For $p=3$ its valuation is one. Thus $Q\mid3m$. The inequality $s^2\le4Q$ gives $D^6\le108m$, hence $D\le35$. The script checks every divisor $s$ of $mD^3$ in this range, also covering $D=1$. It uses $3(a-b)^2=4mD^3/s-s^2$.
* If $p\nmid s$, then $s\mid m$, so $s$ is one of $2,1238,28394,17575886$. In $\mathbb Z[\omega]$, with $\omega^2+\omega+1=0$, the factors $a+b\omega$ and its conjugate are coprime. A common prime away from 3 would divide both integer coordinates, and $3\nmid s$ rules out the ramified prime. Their norm is $(m/s)D^3$. Unique factorization gives $a+b\omega=\gamma(u+v\omega)^3$. To enumerate $\gamma$, choose one conjugate Eisenstein prime above each factor of $m/s$ and multiply by one of $1,\omega,\omega^2$. Signs are cubes. Writing $\gamma=g+h\omega$ makes $a+b=s$ the binary cubic equation
  $$
  (g+h)(u^3-3uv^2+v^3)+(g-2h)(3u^2v-3uv^2)=s.
  $$
  The four values of $s$ give 27 equations in total. PARI's unconditional solver returns the empty list in every case. The denominator $246795763=79\cdot3123997$ of $P$ proves attainment.

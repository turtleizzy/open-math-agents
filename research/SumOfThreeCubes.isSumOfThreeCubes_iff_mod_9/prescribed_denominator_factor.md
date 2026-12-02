# An exact prescribed factor of a three-cube denominator

Fix an admissible $n$ with no integral representation. A single irreducible cubic $F(u,v)=a u^3+b u^2v+cuv^2+dv^3$, three numerator cubics $N_i$, and a nonzero integer $R$ have the following property. Write $f(T)=F(T,1)$. Choose any $Q\ge1$ coprime to $aR$, any $r$ with $f(r)\equiv0\pmod Q$ and $\gcd(f'(r),Q)=1$, any unit class $w\bmod Q$, and any $L\ge1$. There exist a positive squarefree $m>L$ and integers $X_1,X_2,X_3$ such that
\[
 m\equiv w\pmod Q,\qquad
 X_i\equiv N_i(r,1)\pmod Q,\qquad
 \sum X_i^3=n(Qm)^3,\qquad
 \gcd(X_i,Qm)=1\quad(1\le i\le3).
\]
Every prime factor of $m$ exceeds $L$. Thus $Qm$ is the reduced denominator of each coordinate and the exact exponent of every prime dividing $Q$ is prescribed. Iterating the theorem with $L$ above all previous prime factors gives pairwise coprime cofactors of unbounded size. The theorem applies to arbitrary combinations of powers of good root primes. Choose a simple root separately modulo each prime, lift it to its requested power, and use the Chinese remainder theorem. The formal statement uses the resulting simple residue root modulo $Q$ directly. [Kernel-checked full fixed-target theorem](PrescribedSquarefreeFactorChart.lean)

One can further require $m$ to be prime using Heath-Brown and Moroz's published translated prime-values theorem. The same residue $w$, the same numerator residues, and arbitrary $L$ remain possible. The Lean prime version takes this analytic statement as an explicit hypothesis. The squarefree version above is kernel-checked without an external analytic hypothesis. [Lean prime version](PrescribedPrimeFactorChart.lean) · [Heath-Brown and Moroz, *On the representation of primes by cubic polynomials in two variables*](https://doi.org/10.1112/S0024611503014497)

The fixed-target chart has $a\ne0$, $\gcd(a,d)=1$, and for every primitive pair $(u,v)$ every divisor common to a numerator and $F(u,v)$ divides $R$. It satisfies $\sum N_i^3=nF^3$. Adjust $r$ modulo $Q$ so $h=f(r)/Q$ is coprime to $aQ$. At primes of $Q$ the derivative is a unit, so a further digit can be chosen to make $h\equiv1\pmod Q$. At primes of $a$, choose $r\equiv0\pmod a$, using $\gcd(a,Q)=\gcd(a,d)=1$. The lemma `prepare` implements both choices by integer Bézout identities. [Resultant bound for the fixed chart](CubicCancellation.lean) · [Parameter preparation](PrescribedPrimeFactorChart.lean)

Under $(u,v)=(Qs+rt,t)$, the quotient form is
\[
 G(s,t)=F(Qs+rt,t)/Q=
 aQ^2s^3+(3ar+b)Qs^2t+f'(r)st^2+h t^3.
\]
The rational change of variables preserves irreducibility, and the new endpoint coefficients $aQ^2,h$ are coprime. The specialization $G(s,1)$ is $f'(r)s+h\pmod Q$, so choose $s_0$ with $G(s_0,1)\equiv w\pmod Q$. The positive squarefree sieve retains $s\equiv s_0,t\equiv1\pmod Q$, gives $G(s,t)>L$ with its primes arbitrarily large, and returns a primitive $(s,t)$. Since $t\equiv1\pmod Q$, the original parameter pair is primitive as well. Taking the prime cutoff above $|R|$ guarantees that every resulting numerator is coprime to $Qm$. The prime version applies the translated prime-values result to the very same class of $(s,t)$. In both results $m$ depends on the choices and may grow arbitrarily large; neither supplies the cofactor $m=1$. [Positive sieve in both parameter residues](PositiveSquarefreeClass.lean)

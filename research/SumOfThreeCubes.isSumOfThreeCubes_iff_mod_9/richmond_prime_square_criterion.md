# One explicit prime and square condition for the original conjecture

For any integer $n$ put $t=3n$, $D=t^2-t+1$, $d=3D$, and
$$
 P=((t+1)D,\ 3t-(t+1)D,\ 3t(1-t)).
$$
Write $F(X)=\sum_i X_i^3$ and $A(X,Y)=\sum_i X_i^2Y_i$. Each of the seven possible residues modulo nine is covered by the following sufficient condition. For every admissible noncube $n$, find an integer vector $W$ and integers $k,S$ such that
$$
\begin{aligned}
3k&=n+F(W),\\
q&=3D^2(n+F(W))+A(P,W)+3D A(W,P)\quad\text{is prime},\\
S^2&=\bigl(D(n-2F(W))-A(W,P)\bigr)^2-4qk .
\end{aligned}
$$
Then the sum-of-three-cubes conjecture follows. This sufficient condition is open. The Lean theorem quantifies it as an explicit hypothesis, and its conclusion uses the exact type of the project's declaration. The cube cases have the triple $(b,0,0)$, and reduction modulo nine gives the necessary congruence. [Checked implication and its hypothesis](RichmondPrimeSquareCriterion.lean)

The identity $F(P)=nd^3$ gives a rational point of exact denominator $d$. Indeed $D=t(t-1)+1$ is positive and coprime to $3t$. At three the first coordinate $t^3+1$ is a unit. At any prime dividing $D$, the second coordinate reduces to $3t$, also a unit. The second coordinate is odd and the third even. Thus the same content factor $3$ works for this starting point for every $n$, including all powers of three dividing the target. [Seed, primitivity, and parity proofs](RichmondPrimeSquareCriterion.lean)

Put $V=P+dW$ and $m=D(n-2F(W))-A(W,P)$. The polynomial identity is
$$
   F(-W+sV)-n=3(ds-1)(qs^2+ms+k).
$$
If $S^2=m^2-4qk$, the integers $(m+S)/2$ and $(m-S)/2$ multiply to $qk$. The prime $q$ divides at least one of them, giving an integer root $s$ and the requested integer triple $-W+sV$. The same formulas give $F(V)=9Dq$. [General factorization](FixedDenominatorPrimeDirection.lean) · [Integer root](PrimeQuadraticContent.lean)

For each fixed admissible noncube $n$ and each fixed finite set of places, the prime direction construction produces infinitely many positive primes $q$ for which the displayed quadratic splits at all the specified places, at infinity, and at $q$. This uses the published translated binary cubic prime theorem. The required square must be in $\mathbb Q$ for a single $W$. Prime values from a fixed sector with $F(V)$ comparable to the cube of the coordinate height eventually fail this test by the real height inequality. [Simultaneous local construction and its scope](arbitrary_denominator_prime_directions.md) · [Height inequality](RamifiedDirectionHeight.lean)

# The single denominator and the size of the trace error

Use the [balanced construction](Dec28Balance.md) with an integral normalized seed
\[
 eC=k^4+8nk,\qquad eD=4(k^3-n),\qquad e>0,\qquad k>80(|n|+2)
\]
where $k^3-n$ is supported on primes one modulo three and coprime to $k$. Assume the data and row equations there. In particular $D,C$ are coprime, $U^2=C-D\theta$ with $\theta^3=n$, and $A=C^3+nD^3$. For an integral Eisenstein multiplier $T$, put $m=|T|^2$ and $s=T_{\rm re}+T_{\rm im}$. Write $\ell(X)=X_{\rm re}+X_{\rm im}$ in the integral basis $1,\omega$.

**Theorem.** If $D^3m\le 2C^3$ and the row closes exactly, meaning $\ell(TV)=d$, then
\[
           D^3 |r|\le17920 C^4 k^2,\qquad 0<|r|<A.
\]
Thus no row with $A\mid r$ closes exactly in this range. In particular this excludes the [single-denominator substitution](Dec28SingleFactor.lean) whenever the leading terms satisfy $L|D^3ms-C^3|<C^3$ for an integer $L\ge1$. This last condition forces $0<D^3ms<2C^3$ and $s\ge1$. [Lean statements and proofs](Dec27CREstimate.lean)

The result applies to this particular family of rows. It leaves open smaller $r$, multiplicative rotations having rational coordinates and other constructions of integer triples.

## Proof

First, the [nearest-integer estimate](Dec27CREstimateParity.lean) is
\[
              D^3\le128|C^3-D^3 j|\qquad(j\in\mathbb Z).
\]
In fact
\[
 e^3\big(64 C^3-(k^3+27n)D^3\big)
       =64\cdot27 n^2(10k^6+16nk^3+n^2).
\]
The right side has absolute value below $e^3D^3/2$, using $11664 n^2< k^3$ and $2(k^3-n)\ge k^3$. Now $k^3+27n$ is odd since $k^3-n$ is odd.

The [size estimates on the seed](Dec27CREstimateHeight.lean) give $e\le4$, $k^3\le2D$, $2C\le kD$, $8C\le C^3\le2A$ and $m\le k^4$. For the first of these, $eC\equiv9k^4\bmod(k^3-n)$ implies $e$ is coprime to $k^3-n$, hence divides four.

Assume $|r|\ge4C$. Put $P$ and $G$ as in the balanced construction. At each of the three complex roots of $\theta^3=n$ we have $|D\theta|\le C$ and $|U|\le2C$. Thus
\[
 |P-3Cr^2|\le12 C^2 |r|,
 \qquad |G-3C^2 r^2|\le12 C^3 |r|.
\]
For $x,y,z$ within $b$ of $a\ge b\ge0$, the telescoping product difference satisfies $|xyz-a^3|\le 7ba^2$. Apply this to $P,G$ at the three roots. For every Eisenstein element $X$, $|\ell(X)|\le2|X|$. Using $\sqrt m\le k^2$, the equation
\[
               N(G)=D^3m\,\ell(TN(P))
\]
from exact closure therefore gives
\[
 |C^3-D^3ms|\,|r|\le28 C (C^3+2 D^3 m k^2).
\]
[Complex embedding](Dec27CREstimateEmbed.lean) · [Cubic evaluation](Dec27CREstimateEval.lean) · [Factor bounds](Dec27CREstimateFactor.lean) · [Norm bounds](Dec27CREstimateCore.lean) · [Trace estimate](Dec27CREstimateGap.lean)

Combining with the nearest-integer estimate yields the first bound of the theorem, also immediate for $|r|<4C$. If $A\le |r|$ then
$D^3 C^3\le35840 C^4 k^2$, so $D^2\le17920 k^3$ by $2C\le kD$. This contradicts $k^3\le2D$ and $k>160$. Finally $r=0$ would give $D\mid C$ with $D>1$.

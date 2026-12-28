# Arbitrary bounded clusters of failed levels

[**ThreeCubesResearch.XS.Sparse.exact_iff_annuli**](Dec28XSAnnuli.lean) extends the [lacunary criterion](Dec28XSSparse.md) to sets in which the omitted depths may be close to each other. Given a signed integer $n$, the following are equivalent.

* $n$ is a sum of three integer cubes.
* There are coherent signed triples $T_j$ with $\|T_j\|_\infty<2^j$ and $T_{j+1}\equiv T_j\bmod 2^j$, such that for each $r\ge0$ some $K_r$ bounds
  $$
    \#\{j\in[N,2N]:2^{j+r}\nmid F(T_j)-n\}\quad\text{for all }N\ge0.
  $$

The Lean statement allows a finite initial segment of depths before the bound applies. This is equivalent by adding its length to $K_r$. Both the bound and the failed depths may depend on $r$. The version **shell_threshold** gives one finite surplus $r$ depending only on the digit sequences that works for any level and any bound on the number of failures in each interval. As with the other criteria, the missing step is to construct such triples for every level passing the mod-nine test.

## Two issues with nearby exponents

For $S$ with $\#(S\cap[N,2N])\le K$, every interval of the form $A\le Tx,\ x\le2A$ contains at most a constant depending on $K,T$ members of $S$. See [Bounded.bins](Dec28XSShell.lean). The earlier bound on the multiplicity of any sum of a fixed number of members thus remains valid.

Algebraic independence for the scalar sums of the colors can fail without an extra hypothesis. For example, the two classes at $3^j$ and $3^j+1$ have sums in ratio two. The [marker condition](Dec28XSMarkers.lean) asks that for every color and every $D$ some occurrence $h>D$ has no other element of $S$ within distance $D$. Then [Bounded.independent](Dec28XSShellIndependence.lean) gives joint algebraic independence. In the induction isolating $h+s$, with $s\le R$, choose $h$ with an empty neighborhood of radius $4(R+D)$. A competitor omitting $h$ must have one large summand $x$ in the bin $h\le 2d x,\ x\le 2h$. The remaining sum differs from $h-x$ by at most $R+D$. This pins a second summand $y$ to the bin $h-x\le 2d y,\ y\le2(h-x)$. The radius condition is enough even if $h-x$ is small relative to $h$. Each successive bin has bounded size. The induction on translated sums then applies unchanged.

## Obtaining marked labels by merging exponents

Take the same exceptional vector labels $w_j$ as in [the original argument](Dec28XSSparse.md), with a finite set of possible values. The support is again bounded in the same sense after shifting exceptional depths down by one. We may group a bounded number of consecutive exponents $j\in S$ at a root $i\le j$ by replacing them with the single integer vector
$$
              w'_i=\sum_{j\text{ assigned to }i} 2^{j-i}w_j .
$$
The grouped vectors still take finitely many values if the displacement $j-i$ is bounded. See [weighted labels](Dec28XSValues.lean). This operation preserves the vector sum modulo $2^J$ at **every** precision $J$ even if the last group crosses the cutoff.

Give each exponent an initial weight one. When gathering several together, add their weights. The useful invariant is a fixed $K'$ such that, for every fixed $D$, the total weight on $[N,2N+D]$ is at most $K'$ for all sufficiently large $N$. Initially $K'=2K$ works. If all displacements are at most $R$, the weight after a gathering step is bounded by the previous weight on $[N,2N+D+R]$. This proves [conservation of the bound](Dec28XSGroups.lean) in each of finitely many steps.

Call a label marked if it has the arbitrarily isolated occurrences above. Since the palette is finite, some $B$ ensures that every sufficiently late occurrence of an unmarked label has another exponent within distance $B$. Link exponents across gaps of size at most $B$. The bound on dyadic intervals implies a uniform bound on [component diameters](Dec28XSLinks.lean). Leave a component untouched if it contains only marked labels. Otherwise [gather it at its first member](Dec28XSGather.lean). Every old marked label remains marked, since arbitrarily isolated singletons persist. Each sufficiently late new unmarked label therefore contains an old unmarked member and at least one other member. Thus the minimum weight of a late unmarked member grows by at least one on each step.

After $K'+1$ steps every sufficiently late member has a marked label, since no such weight can exceed $K'$. This is [rich_tail](Dec28XSTransport.lean). Absorb the finite initial segment into the ordinary integral starting vector and use [substitute](Dec28XSTrim.lean) to express the dyadic limit as that vector plus the original short tangent sequence and a combination of the marked independent series. The prior [composition theorem](Dec28XSCompose.lean) permits arbitrary integral exceptional directions, so the enlarged merged labels are harmless.

All named Lean results compiled with the pinned toolchain and have printed axiom dependencies contained in propext, Classical.choice and Quot.sound.

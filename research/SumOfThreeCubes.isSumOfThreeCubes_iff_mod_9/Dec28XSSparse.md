# Exact recovery with lacunary failures

Write $F(x,y,z)=x^3+y^3+z^3$. Let $T_j$ be integer triples satisfying $T_{j+1}\equiv T_j\bmod 2^j$ and $\|T_j\|_\infty<2^j$ at every level $j\ge0$. Call a set $S\subseteq\mathbb N$ **lacunary** if for some positive integer $C$ one has
$$
                  y\le C(y-x)\quad(x<y,\ x,y\in S).
$$
For example, one may omit every power of two or the levels in a more slowly growing geometric progression.

## Result for three cubes

[ThreeCubesResearch.XS.Sparse.exact_iff_sparse](Dec28XSSurplus.lean) establishes the following equivalence for every signed integer $n$.

* $n$ is a sum of three integer cubes.
* There is one coherent sequence of triples as above such that, for every $r\ge0$, there are a lacunary set $S_r$ and a depth $M_r$ with
  $$
            j\ge M_r,\quad j\notin S_r
            \quad\Longrightarrow\quad
            2^{j+r}\mid F(T_j)-n.                                      \tag{1}
  $$

In particular both the set and its relative gap may change with $r$. The same file proves **one_threshold**, a stronger sufficient statement. Given the sequence, one finite precision $r$ suffices for any $n$ and any choice of lacunary exceptions. This $r$ depends on the sequence. It need not be bounded uniformly over the sequences, as the [fixed-surplus examples](Dec28XSWindow.md) already show.

The [fixed-set version](Dec28XSLacunary.lean) and the [original criterion](Dec28XSRecovery.md) follow the same conventions. As before, the size condition can be replaced in the sufficient direction by the weaker requirement $T_{j+1}=T_j+2^j v_j$ with $\|v_j\|_\infty\le2$. The conjecture would follow from (1) at every admissible integer. A construction of such a sequence is still needed.

## Algebraic independence lemma

The key input [Sparse.independent](Dec28XSIndependent.lean) applies in greater generality. Let $S$ be lacunary, and color its elements by a map $c$ such that every color occurs arbitrarily far out. Then
$$
                \alpha_i=\sum_{\substack{k\in S\\c(k)=i}}2^k
                \quad\text{in }\mathbb Q_2
$$
are jointly algebraically independent over $\mathbb Q$. The Lean definitions use coherent finite residues of these series. There are no assumptions on the order of the colors or their relative frequencies.

### Isolating a monomial

The [isolation lemma](Dec28XSIsolation.lean) gives the strong form needed to control carrying. For any word of $d$ prescribed colors and any integer $D\ge0$, one can choose terms $u_1,\dots,u_d$ of those colors such that every sum of at most $d$ members of $S$ within $D$ of $m=\sum u_i$ is a permutation of the chosen terms. Competitors may repeat terms.

Inductively, one can also exclude translated sums of fewer than $d$ members, for any given list of at most $K$ translations. Crucially there is a uniform upper bound on the sum of the selected terms that depends on $K$ and the color word, and is independent of the particular translations.

* For $A,T\ge0$ the number of members of $S$ in $A\le Tx$, $x\le2A$ is at most $2CT+1$. See [Gap.bin_card](Dec28XSSparse.lean). For $A>0$ use the injective integer bins $\lfloor CTx/A\rfloor$.
* Suppose the bound for the remaining $d-1$ colors with a sufficiently enlarged translation budget is $R$. Choose the new term $h$ of the first color with $h>4C(R+D)$ and $2|h-b|\ge h$ for every original translation $b$. This can be done from a fixed list of $K+1$ candidate terms, each more than four times the preceding one. Each $b$ rules out at most one.
* Let $s\le R$ be the sum of the remaining selection. Any competitor for $h+s$ containing $h$ reduces to a competitor for $s$ after removing it. If $h$ is absent, two of its terms $x,y$ satisfy $h\le 2Cd x,2Cd y$ and $x,y\le2h$. Indeed one large term follows from the total. It must be below $h$ by the gap condition, so the remaining terms must still sum to at least $h/C-D$. The new forbidden translation for $s$ is $x+y-h$.
* In a translated competitor with translate $b$ and fewer than $d$ summands, at least one term $x$ has $|h-b|\le 2dx$ and $x\le2|h-b|$. The new forbidden translation is $b+x-h$.

These [extractions](Dec28XSExtract.lean) and the bin bound keep the enlarged budget finite and independent of $h$, $R$, and the actual translations. This proves the induction.

### Reading an isolated coefficient

For each fixed length, the number of ordered representations of $t$ as a sum of members of $S$ is bounded uniformly in $t$. In a representation of length $d\ge1$, the largest term is in $[t/d,t]$. Apply the same bin bound, then remove it and induct on the length. See [Gap.multiplicity](Dec28XSMultiplicity.lean).

Clear denominators in a nonzero polynomial in the $\alpha_i$. By this multiplicity bound the coefficients of $2^t$ obtained by expanding the finite truncations are bounded in absolute value by a fixed $B$. Choose $2^D>B$ and an isolated sum of the colors in a maximal-degree monomial. Only permutations of that monomial contribute to the coefficient at $t=m$, with identical sign. The coefficient is nonzero and all others with $0<|t-m|\le D$ vanish. Work modulo $2^{m+D+1}$. The lower terms together have absolute value strictly below $2^m$ by the geometric sum, so cannot cancel the selected coefficient modulo $2^{m+D+1}$. This is the [carry bound](Dec28XSCarries.lean), applied to the [monomial expansion](Dec28XSPatterns.lean) in the [finite separation theorem](Dec28XSSeparation.lean).

## Returning from exceptional levels to integers

Let $P=(X,Y,Z)$ be the dyadic limit of the triples and put $D=(X^2,Y^2,Z^2)$. Good levels are cofinal, so $F(P)=n$. For a given precision $r$ and two consecutive good levels, Taylor expansion gives $3v_j\cdot D\equiv0\bmod2^r$ once $j\ge r$. Because there are only finitely many possible digits, [threshold](Dec28XSSurplus.lean) chooses one $r$ detecting exactly the violations of $v_j\cdot D=0$. Use (1) at this $r$ and write $S=S_r$.

To collect all exceptions, use the auxiliary triple equal to $T_j$ for $j\notin S$ and $T_{j+1}$ for $j\in S$. Its step at $j$ is $2^j$ times
$$
  \mathbf 1_{j\notin S}v_j+2\mathbf 1_{j+1\in S}v_{j+1}.
$$
If $j+1\in S$, collect this whole digit as an exceptional digit, bounded by six in each coordinate. The remaining digits are zero or short tangent digits. The exceptional support $\{j:j+1\in S\}$ inherits the relative gap. Pass beyond all transient exceptional digit values. If the support is infinite, use its remaining digit values as the colors. The finite support case leaves an ordinary tangent tail. See [exceptions](Dec28XSExceptions.lean), [grouped updates](Dec28XSGrouped.lean), and [recurring labels](Dec28XSPalette.lean).

We have now expressed $P$ as
$$
             P=A(\alpha)+R,\quad A(\alpha)=U+\sum_i w_i\alpha_i,
$$
where $U\in\mathbb Z^3$, the exceptional digits $w_i\in\mathbb Z^3$ can be arbitrary, and $R$ is a series of short digits all orthogonal to $D$. The remaining argument is [Sparse.compose](Dec28XSCompose.lean). We may assume $n\ne0$.

* **No nonzero tangent digit.** The polynomial identity $F(A(\alpha))=n$ specializes at zero to $F(U)=n$.
* **Two independent tangent digits.** Let $m$ be their cross product and $B=m\cdot P$. Then $B P_i^2=n m_i$, so $B\ne0$. Each $B P_i P_j$ has rational square, and $B^3=B(m\cdot P)^2$ is algebraic. Hence all coordinates of $P$ are algebraic. See [algebraic_pair](Dec28XSTangentPair.lean). The $\alpha_i$ remain algebraically independent over the relative algebraic closure of $\mathbb Q$ in $\mathbb Q_2$. Therefore $D\cdot A(\alpha)=n$ [specializes](Dec28XSOrigins.lean) to $D\cdot U=n$. The [short plane theorem](Dec28XSPlane.lean) applies with these two original small directions.
* **One tangent direction $v$.** Write $P=A(\alpha)+tv$. The cubic $F(A+Tv)-n$ has a repeated root $t$ at the parameters. If its constant term vanishes, specialize at zero as in the first case. Otherwise [rational_form](Dec28XSParametric.lean) expresses $t=N(\alpha)/Q(\alpha)$ with $Q(\alpha)\ne0$. Clear denominators in $F(A+tv)=n$ to obtain a polynomial identity. Its partial derivatives, evaluated at $\alpha$, imply $D\cdot w_i=0$ because $D\cdot v=0$. This [transfer](Dec28XSTangentTransfer.lean) only differentiates polynomials. If every $w_i$ is parallel to $v$, then $P-U$ is parallel to $v$. If some $w_i$ is independent, apply the algebraicity argument to $v,w_i$ and specialize the three components of $v\times(P-A(\alpha))=0$ at zero. Again $P-U$ is parallel to $v$. In both cases the [return to the integral line](Dec28XSTangentLine.lean) uses the [short line theorem](Dec28XSLine.lean) with the original $v$.

All named Lean results were compiled with the pinned toolchain. Their printed axiom dependencies are contained in propext, Classical.choice and Quot.sound.

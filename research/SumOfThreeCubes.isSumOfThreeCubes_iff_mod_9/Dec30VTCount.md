# A bounded number of denominator primes, chosen separately at each level

**Paper extension.** Fix an integer \(k\ge0\). In the
[five signed families](Dec30VTBan.md) and the
[paths with integral intermediate triples](Dec30VTRay.md), allow the
set of primes appearing in denominators to depend on the level and
on the path. Require only that at most \(k\) distinct primes occur
in the whole path. Then the positive levels for which such a path
reaches three integer cubes summing to the level, up to sign,
have natural density zero. This remains true for arbitrary cube
multiples of those levels.

In fact we can additionally allow unrestricted use of all primes
in any one fixed set \(E\) with \(\sum_{p\in E}1/p<\infty\).

## Proof

There are eight types of initial conditions, according to
\(n=\pm3w\) in the linear case, or \(3t=d^3n\) with
\(d\in\{\pm1,\pm3,\pm9\}\) in the quadratic case. In each type,
for every prime \(p\equiv1\bmod3\) where \(3\) is a noncube, we
have a residue \(r_p\bmod p\) with both properties below whenever
\(n\equiv r_p\bmod p\).

1. Two entries of every starting triple of this type vanish modulo \(p\).
2. Neither \(n\) nor \(-n\) is a cube modulo \(p\).

Indeed in the linear case take \(r_p=\mp3\). In the quadratic case
take \(r_p=3r/d^3\) where \(r^2-r+1=0\) and \(3r\) is a noncube,
as in [forbidden](Dec30VTForbidden.lean).
Thus **every** such \(p\) at this level must be used in a denominator
somewhere along any successful path of this type. Otherwise
[Ray.keep](Dec30VTRay.lean) preserves two vanishing entries.

After removing \(E\), the detecting primes still have divergent
[reciprocal sum](Dec30VTDiverges.lean). Given \(L>0\), choose
\(k+1\) pairwise disjoint finite sets \(T_0,\ldots,T_k\) of these
primes such that \(\sum_{p\in T_i}1/p>L\) for every \(i\). Choose
them successively, removing only finitely many primes each time.

If \(n\) succeeds, then for its chosen type at least one block
\(T_i\) contains no prime used in the denominators. Therefore
\(n\not\equiv r_p\bmod p\) for **every** \(p\in T_i\).
By CRT the density of this last condition for fixed type and block is
\[
                   \prod_{p\in T_i}(1-1/p)<e^{-L}.
\]
The upper density is at most \(8(k+1)e^{-L}\) by the union bound.
Let \(L\) increase without bound, keeping \(k\) fixed.
The proof for cube multiples follows from [scale_zero](Dec30VTGlobal.lean).

The block argument and the extension to variable prime sets are on paper.
The [fixed finite prime set theorem](Dec30VTRay.lean) is formalized.
This does not constrain representations unrelated to the specified
starting triples or moves. It gives a necessary feature of a successful
general construction from those triples. The number of distinct primes
cancelled must become arbitrarily large, even if each prime is used
only once.

## Primes of the level may be ignored

Every obstructing prime above is prime to \(3n\). Indeed \(p\equiv1\bmod3\),
while \(p\mid n\) would make \(n\) the cube of zero modulo \(p\).
So we can also allow arbitrary denominator primes dividing \(3n\),
even though this set varies with the level. In the block argument
one then selects a block containing no denominator prime **outside**
\(3n\). Any prime in that block for which the level hits its forbidden
residue would necessarily be outside \(3n\), giving the same contradiction.
For the conclusion on cube multiples this observation refers to the
level before rescaling.

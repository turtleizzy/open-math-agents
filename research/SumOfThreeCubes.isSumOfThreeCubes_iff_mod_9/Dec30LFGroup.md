# Simultaneous bounds for partitions of the primes

Put \(F(X)=\sum X_i^3\), \(J(X)=(X_i^2)_i\), and take maximum
norms. Fix any \(n\ne0\) outside the two excluded classes modulo 9
and an integer \(r\ge1\).

**[Grouping theorem](Dec30LFGroup.lean).** There are at most
\((3^{r+1}-1)/2\) labels, a labeling of all primes, and positive
constants \(C,K\). Partition the primes in any way such that
each group contains primes of at most \(r\) different labels.
There is a single [compatible row](Dec30HA.md) \(T\) of level \(n\)
such that for every \(D\) supported in a single group
\[
 \begin{aligned}
   \|T(D)\|^3 &\le C D^4,\\
   0\ne v,\quad D\mid 3v\cdot J(T(D))
      &\quad\Longrightarrow\quad D\le C\|v\|^3,\\
   \|T(Ds)\|^3&\le K s^2(Ds)^4 &&(s\ge1).
 \end{aligned}
\]
All moduli are positive. The row can depend on the partition,
and the constants are uniform over the partitions. The label
restriction is automatic for **every** partition into groups of at
most \(r\) primes. In particular any pairing of the primes can be
chosen in advance and one row handles all the pairs simultaneously.
The label version at \(r=2\) uses thirteen labels and also allows
infinite groups. Prime powers can have arbitrary exponents.

## A fact about ternary colorings

Let \(X=\mathbb F_3^k\), \(k\ge1\), and \(f:X\to\mathbb F_3\).
Then
\[
                 \{x-y:f(x)=f(y)\}
\]
contains a whole hyperplane. Here is the Lean proof.

In \(\mathbb F_7\) let \(\chi(a)=2^a\), well-defined on
\(\mathbb F_3\). The coefficients
\[
                    c_y=\sum_x\chi(y\cdot x)\chi(f(x))
\]
[sum to](Dec30LFSeven.lean) \(3^k\chi(f(0))\ne0\), by translating
the frequency index in a nonzero coordinate when \(x\ne0\).
Choose any \(y\) with \(c_y\ne0\).

If \(d\) is missing from the difference set, then the colors on
\(x,x+d,x+2d\) are distinct for every \(x\).
If \(y\cdot d=0\), their three contributions to \(c_y\) sum to zero
because \(1+2+4=0\) in \(\mathbb F_7\). Summing this over \(x\)
gives \(3c_y=0\), a contradiction. Thus the kernel of \(y\) lies
in the difference set. If \(y=0\), any hyperplane now works.
See [plane](Dec30LFRainbow.lean).

## Applying the coloring lemma

Take \(k=r+1\). In the [projective construction](Dec30QCRay.md)
a point \(d\) of projective space indexes a cubic branch. For each
prime \(p\) there is a coloring \(f_p\) on \(X\) such that each
nonzero difference of a same-color pair gives a branch valid at
that prime. Use the lemma to choose a projective normal \(\tau(p)\)
annihilating a hyperplane of such differences. Then a common
branch works at **all** primes whose labels are perpendicular to
its index. This is the [labeling theorem](Dec30LFLabel.lean).

In fact it suffices that each group have all its labels in some
hyperplane, which may depend on the group. Any \(r\) labels
satisfy this condition, by pigeonholing their \(r\) scalar tests
on \(3^{r+1}\) vectors. Assign the corresponding branch to each
group, splice the prime data as in [the four classes](Dec30LFFour.md)
and choose minimum representatives. The latter choice preserves
the homogeneous inequality, since it preserves residues. The
[partition theorem](Dec30LFUniform.lean) follows.

These Lean results leave a dependence on the factor \(s\) at
moduli crossing groups. They give no uniform critical bound on
all moduli at once.

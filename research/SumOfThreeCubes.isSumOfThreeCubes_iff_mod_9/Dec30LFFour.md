# One compatible row on four classes of primes

The results here are Lean-verified. Put \(F(X)=\sum X_i^3\) and
use the maximum norm. For every nonzero signed integer \(n\) outside
\(4,5\bmod9\) there is a partition of the primes into at most four
classes, a [compatible row](Dec30HA.md) \(T\) and a constant \(K\)
with
\[
            \|T(Ds)\|^3\le K s^2(Ds)^4                           \tag{1}
\]
for all positive \(D,s\) such that all primes of \(D\) belong to
one class. See [mixed_four](Dec30LFEstimate.lean). The factorization
need not be coprime. All factorizations use the same row, so one
can use the most favorable decomposition at each modulus. Taking
\(s=1\) permits arbitrarily many primes from one class.
The level zero has the constant zero row.

There is also a restriction on any remaining
[forbidden mark](Dec30LFDual.md). For the row in
[four_blocks](Dec30LFFour.lean), fix the constant \(K_0\) below
and a positive integer \(s\). At any top modulus \(L>0\), suppose
a mark of price \(s^2 K_0\) with data \(B\mid q\mid L,V,z\)
removes \(T(L)\). Then for every divisor \(D\) of \(B\) whose
primes all lie in one class,
\[
                        s^2D^2 q<B^3 .                         \tag{2}
\]
In particular \(B/D>s\). This is [Blocks.mixed](Dec30LFMixed.lean).
Changing to the minimum representatives for (1) leaves (2) valid
when the top triple is taken at level \(L^2\), so that its
reduction modulo \(L^2\) is fixed. The proof does not assume
that the mark is simple.

## Constructing the four classes

Use the [projective construction](Dec30QCRay.md) in dimension two.
It gives at most four sets of primes whose union contains every
prime. Each set comes with a row governed by one cubic field on
all supported moduli. Assign each prime to any one set containing it.
[Combine](Dec30LFBlocks.lean) the local data by CRT, choosing the
original representatives on moduli supported on one class.
The resulting \(T\) has, for every such \(D\), a common constant
\(C\) with
\[
   \|T(D)\|^3\le CD^4,\qquad
   0\ne W\in\mathbb Z^3,\quad D\mid3J(T(D))\cdot W
       \quad\Longrightarrow\quad D\le C\|W\|^3,
\]
where \(J(X)=(X_i^2)_i\). Put \(K_0=24^3 C^2|n|^6\).

## From perpendicular vectors to directions

Suppose \(V\) is primitive and \(nV\equiv(V\cdot X)J(X)\bmod D\)
with \(X\equiv T(D)\bmod D\). [Pigeonhole](Dec30LFTransversal.lean)
gives a nonzero \(W\) with \(V\cdot W=0\) and
\(\|W\|^2\le24\|V\|\). Indeed take the dot products with \(V\) of
all triples in \([0,k]^3\) for \(k=\lfloor\sqrt{6\|V\|}\rfloor+1\).
There are more triples than possible values.

Taking the dot product with \(W\) in the congruence and multiplying
again by \(J(X)\) shows \(D\mid n V_i J(X)\cdot W\) for all \(i\).
[Primitivity](Dec30LFCancel.lean) cancels the entries of \(V\)
jointly. Thus \(nW\) satisfies the homogeneous inequality, giving
\[
             D^2\le C^2|n|^6\|W\|^6\le K_0\|V\|^3.              \tag{3}
\]
This [estimate](Dec30LFLower.lean) applies to every divisor \(D\)
as in (2) by compatibility. The size cutoff for a mark gives (2).

## Additional factors

Take \(L=Ds\). Every \(B\mid L\) has \(B\mid\gcd(B,D)s\).
Applying (3) to \(\gcd(B,D)\) shows that the primitive test at
price \(s^2 K_0\) has no direction below its size cutoff, for
any \(B\mid q\mid L\). This proves [Blocks.faces](Dec30LFMixed.lean).
By [the lifting bound](Dec30LFEstimate.lean) there is a compatible
representative at \(L\) with cubed size at most \(72\cdot48^3s^2K_0 L^4\).
[Choose a minimum](Dec30LFMinimum.lean) once at every modulus to
obtain (1).

The dependence on \(s\) leaves the unrestricted critical growth
problem open. A uniform estimate on all mixed moduli is still
needed for that approach to the signed conjecture.

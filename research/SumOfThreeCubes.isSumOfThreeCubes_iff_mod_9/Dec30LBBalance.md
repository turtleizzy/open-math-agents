# Two small minima of comparable length

We strengthen the conclusion of [Two short directions](Dec30LB.md).
This is a paper argument using the same dimension-two and
dimension-three approximation inputs. We use maximum norms unless
specified otherwise.

**Theorem.** Let \(P_p\) be primitive local directions at all primes
outside a fixed finite set. Suppose at least one of these directions
\(P_s\) lies on no rational ray. Let \(L(q)\) and \(\lambda_i(q)\)
be as in the linked note. There is a sequence of allowed moduli with
\[
       \lambda_2(q)\to0,\qquad \lambda_2(q)/\lambda_1(q)=O(1).
                                                               \tag{1}
\]
If the approximation inputs hold on a restricted set of primes,
the same proof works there. We require the planar input with
arbitrary finite exclusions, the spatial input at powers of \(s\)
with arbitrary finite exclusions away from \(s\), and at least one
allowed prime \(r\ne s\).

## Preserving the shortest ray

Suppose (1) fails. For every fixed prime \(p\) there is a number
\(\tau_p>0\) such that if \(\lambda_1(q)<\tau_p\), every shortest
vector at \(q\) and every shortest vector at \(pq\) lie on the
same rational ray. Indeed both lie in \(L(q)\), and the second
has length at most \(p\) times the first because \(p L(q)\subset
L(pq)\). Independent vectors here would give
\(\lambda_2(q)\le p\lambda_1(q)\). The negation of the assertion
would supply (1) with this fixed \(p\).

Fix \(r\ne s\). Take an arbitrarily large \(A\) with
\((r/A)^{1/3}<\tau_r\). Set \(C=64(100A^2)^3\) and use the
planar input with threshold
\[
                      H>64(AC)^{2/3}
\]
and with the primes of \(rs(6C)!\) excluded, in addition to the
original exclusions. Denote the resulting modulus by \(N\).
Choose \(J\) large enough that \(s^J>6CN\).

In the preparation of (2) of [the preceding note](Dec30LB.md)
use \(J\) spare powers instead of \(N\). Start with a shortest
vector, taking the initial spatial threshold sufficiently stringent
that after removal of content and backing off \(s^J\) the normalized
length is strictly below
\[
              \min\bigl(A^{-1/3},\tau_s,\min_{p\mid rN}\tau_p\bigr).
\]
This is allowed since \(N,J\) have already been fixed. Dividing
content preserves shortestness. In the notation \(X=dW_0\),
\(g=\gcd(m,d)\), a shorter vector at \(m/g\), multiplied by \(g\),
would be shorter than \(X\) at \(m\). When backing off the
\(s\)-powers the primitive vector \(W_0\) remains present and the
normalized length never exceeds its bound at the last step.
Thus the assertion about \(\tau_s\), applied at each smaller
modulus, keeps the same shortest ray. Primitivity makes \(W_0\)
itself shortest. Extending to each last matching power of a prime
of \(rN\) only decreases its normalized length, so the same argument
works. Finally when increasing the \(r\)-exponent past the last
match, use \(\tau_r\) up to the first crossing as before. At each
step the new multiple of \(W_0\) is shortest on that ray.

Thus we have a good \(Q\) and a **globally shortest** \(W\in L(Q)\)
with
\[
  Q^2\le A\|W\|^3<rQ^2,\quad W\in L(Qs^J),\quad
  W\notin L(Qp)\ (p\mid N).
\]
In addition \(W\) is primitive at \(s\), as it is \(r^j W_0\)
with \(W_0\) primitive. These properties also cover the case
where \(Q\) shares primes with \(N\).

## Balancing at a first transition

Use the same independent frame \(W,U,V\), with cubed lengths
bounded by \(C Q^2\), and the same planar test to get \(b\mid N\),
\(g,u,v\) with \(H\max(|u|,|v|)^2<b\). Take \(l_0=s^{j_0}\)
with \(l_0^2\le b<s^2l_0^2\). Use a **centered** residue \(z\)
in the lift. The independent vector
\[
                  Z=zW+l_0(uU+vV)\in L(Qbl_0)
\]
satisfies
\[
 \|Z\|\le b\|W\|/2+2b(CQ^2)^{1/3}/\sqrt H
               < b\|W\|.
\]
For every \(0\le j\le J\), the shortest vector on the ray of \(W\)
in \(L(Qbs^j)\) has length precisely \(b\|W\|\). The vector
\(bW\) belongs to this lattice. Every vector there on the ray is
an integer multiple of \(W\) by shortestness at \(Q\). At each
\(p\mid b\) the failed first digit forces the coefficient to be
divisible by \(p^{v_p(b)}\), by factoring out all its \(p\)-powers
from the minors.

At \(j=J\) no independent vector \(X\) of length less than
\(b\|W\|\) is possible. For some \(Y\in\{U,V\}\),
\(\det(W,X,Y)\ne0\), and
\[
                Q^2s^J\mid\det(W,X,Y).
\]
The \(Q^2\) contribution holds at every prime by membership at
\(Q\). At \(s\) one subtracts multiples of \(W\) from \(X,Y\)
to make the results divisible by \(s^{v_s(Q)+J}\) and
\(s^{v_s(Q)}\) respectively, using primitivity of \(W\) at \(s\).
But the absolute determinant would be at most
\(6b\|W\|^2\|Y\|\le6NC Q^2\), impossible.

Take the first \(j>j_0\) with no shorter independent vector.
At \(q=Qbs^j\), the first minimum before normalization is
\(b\|W\|\). A shorter independent vector from the preceding
modulus, multiplied by \(s\), witnesses that the second minimum
is at most \(s\) times the first. Finally
\[
 \lambda_2(q)^3\le \frac{s^3 b^3\|W\|^3}{Q^2 b^2 s^{2j}}
                   < s^5 r/A .
\]
Letting \(A\) grow contradicts failure of (1). The proof also
works in the Euclidean norm by equivalence of norms.

The rank-two and rank-three approximation inputs here use the
paper rigidity theorem. The Lean files in the preceding note
establish the unbalanced conclusion under explicit input
hypotheses. The extra shortestness and transition arguments
are supplied here separately.

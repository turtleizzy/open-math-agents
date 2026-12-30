# An exponential lower bound for arbitrary menus with a homogeneous guard

This is a paper argument. It uses the transformed-line entropy bound in
[the rigidity proof](Dec29FXRigid.md#counting-transformed-lines) and
an effective form of Chebotarev. The rows may choose unrelated lines at
every prime, with no algebraicity assumption. A single row must work
on the whole chosen prime support. The last section treats a different
hypothesis in which the row can be chosen again at each modulus.

Let \(\mathcal P\) be a cofinite set of primes. Take \(R\) systems of
primitive local rows \(P_{i,v}\in\mathbb Z_v^3\) for \(v\in\mathcal P\).
At positive moduli supported there put
\[
 L_i(q)=\{w\in\mathbb Z^3:w\in\mathbb Z_vP_{i,v}+q\mathbb Z_v^3
                                  \text{ at each }v\mid q\},
 \qquad \lambda_i(q)=q^{-2/3}\min_{0\ne w\in L_i(q)}\|w\|_\infty.
\]

**Support theorem.** Fix \(r\ge3\). Suppose for every set of at most
\(r\) primes in \(\mathcal P\) some \(i\) has
\(\lambda_i(q)\ge\epsilon>0\) throughout the moduli supported there,
with the same \(\epsilon\) across all sets. Then
\[
                        R\ge\frac{3^{r-1}-1}{2}.                    \tag{1}
\]
In fact one can prescribe two primes to be in every tested set of
size \(r\).

For cubic families of nonzero level \(n\) use
\(P_{i,v}=J(U_{i,v})\) at primes outside \(3n\), where \(U_{i,v}\)
is the compatible local limit. These directions are primitive. A
uniform positive lower bound on the normalized polar minimum also
suffices for (1). The normalized polar lattice is the dual of
\(q^{-2/3}L_i(q)\), so compactness and continuity of duality give a
positive lower bound in the other lattice. Thus the number of rows in
[the finite menu construction](Dec30QCRay.md) is within a bounded
factor of optimal, even allowing arbitrary local systems. For \(r=3\)
the resulting bounds are 4 and 40. This conclusion depends on the
homogeneous guard. It leaves open what affine height alone can achieve.

## A fixed pair of primes and the remaining primes

Fix two distinct primes \(p,t\in\mathcal P\). For one system suppress
the subscript \(i\) and write \(A\) for all primes \(q\in\mathcal P\)
different from \(p,t\) for which \(\lambda\ge\epsilon\) on the whole
support \(\{p,t,q\}\). In the rest of this section \(q\) denotes a prime.

We prove the following assertion. Along any sequence \(X\to\infty\)
with
\[
                    \#(A\cap[1,X])=X^{1-o(1)},                     \tag{2}
\]
there exists a cubic field \(K_X\) with an integral generator all of
whose conjugates have absolute value at most \(X^{o(1)}\), such that
at most \(X^{o(1)}\) primes of \(A\cap[1,X]\) are inert in \(K_X\).
The field may vary along the sequence.

For \(q\in A\), let \(B_q\) have rows a basis of \(L(q)\) with
\(\det B_q=q^2\) and \(\|B_q\|\ll q^{2/3}\), by lattice compactness.
By [(8) of the rigidity proof](Dec29FXRigid.md#counting-transformed-lines)
the projective rows \([P_pB_q^{-1}]\) occupy at most
\(\exp(o(H))\) classes modulo \(p^H\). Indeed its entropy argument
at the two places \(p,t\) uses exactly the uniform compactness at
\(q p^{3a}t^{3b}\) for \(a,b\ge0\), along with the bounded bases at
\(q\). No bound at moduli involving two different auxiliary primes
is needed. We also have
\[
 0\ne w\in\mathbb Z^3,\quad p^j\mid P_p w
                  \quad\Longrightarrow\quad\|w\|\gg p^{j/3}         \tag{3}
\]
for columns \(w\), using the bounded bases at powers of \(p\).
Here and below we can use any fixed equivalent matrix norm.

Take \(H=\lceil 1000\log_p X\rceil\). Within each projective class,
each ordered pair of distinct primes \(q,q'\) gives
\[
 D=\operatorname{adj}(B_q)B_{q'},\qquad
 \det D=q^4(q')^2,\qquad
 \|D\|\ll X^2,\qquad P_pD\equiv cP_p\bmod p^H.                    \tag{4}
\]
Indeed the two projective rows agree up to a unit modulo \(p^H\),
and \(\det B_q\) is a unit there. These matrices commute across
all classes. A nonzero column of an additive commutator would
contradict (3), since it has norm \(O(X^4)\).

Every \(D\) has irreducible characteristic polynomial. Otherwise an
integral eigenvalue \(\alpha\) exists and is \(O(X^2)\). The matrix
\(D-\alpha I\) is nonzero by its determinant data in (4). If
\(c-\alpha\) is divisible by \(p^{\lfloor H/2\rfloor}\), use any
nonzero column of \(D-\alpha I\) in (3). Otherwise take a nonzero
integral column in its kernel of norm \(O(X^4)\), by minors. Pairing
it with \(P_p\) again contradicts (3).

Thus all these matrices lie in a single cubic field \(K_X\) inside
the rational matrix algebra, by taking the centralizer of one of them.
There is at least one matrix by (2) and the class count. For an
element of this field its determinant is the field norm, since
\(\mathbb Q^3\) has dimension one over the field. At an inert prime its
nonzero determinant has valuation divisible by three. By (4) only
singleton classes can supply inert primes, accounting for \(X^{o(1)}\)
exceptions.

## A small generator from inverse bases

Choose a largest class. By (2) it has \(X^{1-o(1)}\) members.
For each \(q\) there define
\[
          C_q=qB_q^{-1}=\operatorname{adj}(B_q)/q.
\]
This matrix is integral because \(B_q\) has rank at most one modulo
\(q\). It satisfies \(\det C_q=q\), \(\|C_q\|\ll X^{1/3}\). Fix a
member \(q_0\) of this class. Since \(B_{q_0}^{-1}B_q\in K_X\),
all \(C_q\) lie in the rational space \(K_X C_{q_0}\) of dimension
three.

For any fixed \(\delta\in(0,1/3)\), cover the relevant ball in the
real span of this space by \(O(X^{1-3\delta})\) cubes in orthonormal
coordinates of side \(X^\delta\). A cube contains
\(X^{3\delta-o(1)}\) or more distinct matrices, by the determinant
distinction. These cannot be collinear since integral matrices on a
line in that cube are separated by at least one in Euclidean norm.
Hence two independent integral differences \(D_1,D_2\) have norm
\(O(X^\delta)\). Every nonzero element of \(K_X C_{q_0}\) is invertible.
The integral matrix \(D_1\operatorname{adj}(D_2)\) lies in \(K_X\)
and is nonscalar, so it generates the field. Its conjugates are
\(O(X^{3\delta})\) by the eigenvalue bound. Taking \(\delta\) to
zero in steps proves the claimed \(X^{o(1)}\) bound.

## Choosing the remaining primes

Return to the \(R\) systems and the corresponding sets \(A_i\).
Pass to a sequence of \(X\)'s on which
\[
         \frac{\log(1+\#(A_i\cap[1,X]))}{\log X}
\]
has a limit for every \(i\). For the indices with limit below one,
discard all their primes up to \(X\), a total of \(O(X^{1-\eta})\)
for some fixed \(\eta>0\). For each remaining index take the field
\(K_{i,X}\) just constructed and discard its exceptional primes.
Also discard the finitely many initial exclusions and \(p,t\).

Let \(L\) be the compositum of the Galois closures of these fields,
with \(G=\operatorname{Gal}(L/\mathbb Q)\). Its degree is bounded
in terms of \(R\) and its discriminant is \(X^{o(1)}\). Indeed the
roots of the small generators' characteristic polynomials are
algebraic integers of size \(X^{o(1)}\) under all embeddings.
An integral combination of these roots with bounded coefficients
separates all embeddings of \(L\). For each pair of embeddings avoid
one proper linear equation in a grid whose side exceeds the number
of pairs. The discriminant of this primitive element bounds the
field discriminant.

Each conjugacy class of \(G\) is represented by \(X^{1-o(1)}\) or
more unramified primes up to \(X\). We use the lower bound in
[Thorner–Zaman, equation (3-2)](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-s.pdf#page=17)
with base field \(\mathbb Q\). At bounded degree the required lower
threshold on \(X\) is polynomial in the discriminant and the loss
in the count is at worst a fixed power of that discriminant times
a logarithm. The finitely many fields of bounded discriminant may
be handled by ordinary Chebotarev. If there are no remaining indices,
one can choose any sufficiently large primes outside the discarded set.

Let \(H\) be a Sylow 3-subgroup of \(G\). Its projection on the
three conjugates of each remaining cubic field is cyclic of order
three, because the full action is transitive and the image of a Sylow
subgroup is a Sylow subgroup. Consequently a uniform element of \(H\)
acts without a fixed point on each specified triple with probability
\(2/3\). For any nonempty list of \(m\) remaining indices, some
element acts without a fixed point on **strictly more** than \(2m/3\)
of them, since the identity acts trivially. Choose a prime from this
conjugacy class outside the discarded set and outside earlier choices.
It is inert in each of the detected cubic fields, eliminating those
rows from the support.

Write \(s=r-2\) and \(N_s=(3^{s+1}-1)/2\). If \(R<N_s\), one
choice leaves fewer than \(N_{s-1}\) indices since
\(N_s=3N_{s-1}+1\). Iterating, at most \(s\) primes eliminate all
indices, since \(N_0=1\). Together with the original two anchors this
contradicts the support hypothesis, proving (1).

## A pointwise choice

If the row may change with every modulus, the following weaker result
holds. For any \(R\) systems and \(\epsilon>0\) there exists **one**
modulus on at most \(R+2\) primes where all \(R\) normalized minima
are below \(\epsilon\). The two anchor primes may again be prescribed
among the allowed primes.

Indeed for one system some modulus supported on the anchors and at
most one other prime has minimum below \(\epsilon\). Otherwise the set
\(A\) in the preceding argument would contain every auxiliary prime,
contradicting the assertion for \(s=1\). By compactness of the product
of local projective spaces the multiplier can be bounded independently
of the system. The same bound, enlarged in terms of \(\epsilon\),
works starting at any modulus \(m\). This follows by
[the bounded-basis substitution](Dec29FXRigid.md#a-uniform-consequence-at-every-starting-modulus)
at \(m\) when \(\lambda(m)\ge\epsilon\), and by taking multiplier
one otherwise.

Induct on \(R\), keeping the bound on the multiplier uniform in the
starting modulus. Reserve a bound \(B\) for the final system at
threshold \(\epsilon\). Use the induction hypothesis at threshold
\(\epsilon B^{-1/3}\) on the other systems, then append the multiplier
for the final system. The previous minima grow by at most \(B^{1/3}\)
since \(bL_i(q)\subseteq L_i(bq)\). At most one extra prime is used at
each step. This excludes a fixed finite menu for a pointwise homogeneous
guard at all moduli.

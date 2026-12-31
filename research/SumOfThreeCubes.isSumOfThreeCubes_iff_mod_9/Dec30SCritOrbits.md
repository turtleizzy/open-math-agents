# Entropy on compact orbits for several coordinates

This paper note develops the
[compact-orbit argument](Dec30BAEntropy.md) for a second proof
of the [product obstruction](Dec30SCritProduct.md). The new proof
will use ordinary measure theory and finite-dimensional arithmetic.
The compact-orbit and shear approach follows the earlier notes
[BAEntropy](Dec30BAEntropy.md) and [BAAffine](Dec30BAAffine.md).
The broader strategy of comparing unipotent returns at two places
comes from [Einsiedler and Lindenstrauss](https://arxiv.org/pdf/2307.04163).
Here the needed recurrence and invariance implications are proved
using the compact-orbit arguments, without appealing to their
classification or recurrence theorems.

## Notation

Fix a finite set \(S\) of at least two primes, \(V=S\cup\{\infty\}\),
\(R=\mathbb Z[1/S]\). Use a finite product of copies of the linear
or affine spaces in [BAEntropy](Dec30BAEntropy.md#spaces-and-conclusions).
Thus the linear group is \(\mathrm{SL}_3\), the affine group
\(P\) consists of matrices
\(\left(\begin{smallmatrix}g&0\\y&1\end{smallmatrix}\right)\)
with \(g\in\mathrm{SL}_3\), and at each coordinate we take the
quotient of the group over \(\prod_{v\in V}\mathbb Q_v\) on the
left by its group over \(R\).
The simultaneous actions \(T_s\) have formulas
\[
        g\longmapsto gD_s,\qquad
        (g,y)\longmapsto(gD_s,s^{-4}yD_s),\qquad
        D_{s,s}=\operatorname{diag}(s^{-2},s,s),
\]
where \(D_s\) is identity outside \(s\). All right actions by local
subgroups below are at a single finite place unless otherwise
specified. They are free by the identity component at infinity
of any element supported there and the diagonal arithmetic quotient.
The same applies to products of groups at several finite places.

Use \(U_s\) for the group of expanding displacements for \(T_s\).
In one affine coordinate its elements have the form
\[
     \begin{pmatrix}1&0&0\\ \beta&I_2&0\\ z&\gamma&1\end{pmatrix}.
\]
In linear coordinates keep only the first two blocks. The group
\(V_s\) consists of matrices with a row \(\alpha\) in position
\(12\) of the \(1+2\) linear blocks, diagonal identity and all
other entries zero, including the translation. These displacements
expand under \(T_s^{-1}\). At a product take the product groups.
An action \(T\) on points acts by \(\alpha_T\) on displacements
in \(T(xh)=T(x)\alpha_T(h)\). The respective coordinates
\(\beta,\gamma,z\) expand by \(s^{-3},s^{-3},s^{-6}\) under
\(\alpha_{T_s}\), and the upper row by \(s^{-3}\) under
\(\alpha_{T_s^{-1}}\). At a different finite place these actions
are isometries preserving the integral subgroups. At infinity the
linear action on displacements is trivial and the translation
is multiplied by \(s^{-4}\) under \(T_s\).

Throughout, entropy means measure entropy, using natural logarithms.
For an invariant factor \(\mathcal C\) use relative entropy defined
by conditioning each whole partition name on \(\mathcal C\).
Factors in use are given by standard Borel maps with an invertible
induced action. We use
\[
             h_\mu(T)=h_{\mathcal C}(T)+h_\mu(T\mid\mathcal C).
                                                                    \tag{1}
\]
For reference the lower bound follows by adjoining any finite
partition from the factor to a finite partition of the full space,
and conditioning the latter name on the full factor. For the upper
bound fix a full-space finite partition \(\eta\), and a block length
\(b\). Choose a finite factor partition \(\zeta\) so that
\(H(\eta_0^{b-1}\mid\zeta)\) is arbitrarily close to
\(H(\eta_0^{b-1}\mid\mathcal C)\), by finite approximation.
Adjoin the entire length-\(N\) factor name and bound the conditional
entropy of the length-\(N\) \(\eta\)-name by the sum over blocks
of length \(b\) of the bounds using only the corresponding
block-start \(\zeta\)-symbol. Divide by \(N\), let \(N\) and then
\(b\) tend to infinity, and take the supremum. This proves (1).

## A rate identity and a lower bound

Take a compact open subgroup \(W_0\) of a finite-place expanding
group \(W\), \(W_j=\alpha_T^j W_0\), increasing with finite successive
index \(D\), shrinking to the identity for negative time and
exhausting \(W\). All such subgroups here are integral in suitable
fixed local bases. Write \(\mathcal H_j^W\) for the orbit sigma
algebra and \(\pi_j^W\) for its quotient map. A finite label \(\iota\)
specifies the finer \(W_{-1}\)-orbit in the \(W_0\)-orbit, using a
Borel section as in [BAEntropy](Dec30BAEntropy.md#the-expanding-groups).
Put
\[
       c_\mu(T,W\mid\mathcal C)
              = H_\mu(\iota\mid\mathcal H_0^W\vee\mathcal C).
\]
For the trivial factor omit \(\mathcal C\). For every such group
and invariant probability,
\[
        h_\mu(T\mid\mathcal C)\ge c_\mu(T,W\mid\mathcal C).          \tag{2}
\]
Indeed the \(N\)-symbol name of \(\iota\) together with
\(\mathcal H_0^W\) gives precisely \(\mathcal H_{-N}^W\).
The conditional name entropy over \(\mathcal H_0^W\vee\mathcal C\)
is therefore \(N c_\mu(T,W\mid\mathcal C)\) by the chain rule
and invariance. Equality \(c_\mu(T,W)=\log D\) forces invariance
under \(W\). All \(D^N\) suborbits inside the original orbit have
uniform conditional mass for each \(N\). These cosets generate
its Borel sets, giving Haar conditional laws. Conjugate by \(T\)
to obtain the assertion on all \(W_j\).

We have equality in (2) in the following cases.

* For \(T=T_s\), take \(W=U_s\).
* For \(T=T_s^{-1}\) on linear coordinates only, take \(W=V_s\).
* For \(T=T_r^{-m}T_s^n,\ m,n>0,\ r\ne s,\ s^n>r^m\), take
  \(W=V_r\times U_s\). The size condition can be omitted in the
  linear case.
* At one linear coordinate one can use any integral-weight local
  diagonal of determinant one with the corresponding strictly
  expanding block group, also when all three weights are distinct.
* At one affine coordinate one can use \(g\mapsto gD\),
  \(y\mapsto s^{-8}yD\), with \(D\) at \(s\) having weights
  \((-1,-1,2)\) in some order, identity elsewhere. The expanding
  group consists of the expanding two linear entries and all
  translations at \(s\). The displacement weights in absolute
  value at \(s\) are powers \(s^3\) for the linear entries and
  \(s^6,s^9,s^9\) for translations.

These cases also admit fixed changes of local bases. In all of
them there is no expansion outside the stated finite places,
including at infinity.

Here are details for equality, refining
[the zero-rate argument](Dec30BAEntropy.md#coding-between-compact-orbits).
The small-lift relation is \(g^{-1}g'\in B W_0\) with \(B\)
a sufficiently small product neighborhood of identity.
At each expanding place use principal congruence neighborhoods
in the indicated bases. An element of such a neighborhood factors as
a nonexpanding block-triangular matrix times a member of
\(W_{-1}\) at the same congruence depth, by block elimination
with unit pivots. This works in the affine case with only the
upper linear entries expanding too. There the nonexpanding
part includes all translations. The subgroup \(W_0\) normalizes
the local congruence neighborhoods. Thus, if the final \(W_0\)
factor in the relation is in \(W_{-1}\), the relation holds for
the next lifts under \(T\). At other places the neighborhoods
are preserved or contracted.

Take a finite partition \(\eta\) from \(\mathcal H_0^W\) with \(M\)
atoms and choose a compact set \(K\) of measure \(>1-\epsilon\)
where the \(\eta\)-symbol, the \(\iota\)-symbol and the section
composed with \(\pi_0^W\) are continuous. This uses Lusin's
theorem. For lifts in the relation with both points in \(K\),
the \(\eta\)-symbols agree, and if the \(\iota\)-symbols agree
the relation is preserved to the next step. Otherwise taking
the neighborhoods to identity and passing to compact limits
would give two points on the same \(W_0\)-orbit, with the same
\(\eta\)-symbol, and, in the second case, on the same
\(W_{-1}\)-orbit. Freeness and openness of \(W_{-1}\) in \(W_0\)
give the claims. At a time outside \(K\), any collection of lifts
in the relation pairwise can be split into at most \(D\) parts
keeping the relation at the next step. Fix one reference lift
and split the others by the \(W_{-1}\) coset of the final \(W_0\)
factor relative to it, using normalization of the congruence
neighborhoods as in BAEntropy.

In a given fiber of the factor record the initial chart in a
finite cover of \(K\) small enough to give the lift relation,
and the word of visits to \(K\). Use a separate symbol for a
start outside \(K\). For a start in the cover and \(b\) times
outside \(K\), give each possible joint \((\eta,\iota)\)-name
the weight
\[
    \prod_{j=0}^{N-1}
       \Pr_\mu(\iota=\iota_j\mid\eta=\eta_j,\ \psi=\psi_j),
\]
using regular conditional probabilities and the successive
factor values \(\psi_j\). The total weight of possible names is
at most \((DM)^b\). In fact at a visit the \(\eta\)-symbol is
fixed within a current part, and branching according to \(\iota\)
has total weight one and preserves the lift relation. Outside
\(K\) allow the \(D\) parts above, then each of the \(M\) choices
of \(\eta\) and all \(\iota\)-symbols. This gives the bound by
induction on the name length. It is just a bound on a finite set
of possible names. No measurable choices of intermediate splits
are required.

Entropy in each such fiber is at most the expected negative log
weight plus \(b\log(DM)\), by normalizing the weights and using
the entropy inequality. Starts outside \(K\) cost at most
\(N\log(DM)\) on that part. The visit word costs at most
\(N H_2(\epsilon)\), and the mean number of missed visits is at
most \(\epsilon N\). Hence
\[
      h_\mu(T,\eta\mid\mathcal C)
        \le H_\mu(\iota\mid\eta\vee\mathcal C)
              +2\epsilon\log(DM)+H_2(\epsilon).
\]
Here \(H_2\) denotes binary entropy. Send \(\epsilon\) to zero
and refine \(\eta\) inside \(\mathcal H_0^W\) to obtain the bound
\(c_\mu(T,W\mid\mathcal C)\) for all partitions from that sigma
algebra. The same holds at every \(\mathcal H_{-j}^W\) by
invariance. They increase to the full sigma algebra, proving
equality by finite-partition approximation.

## Separating two primes

For every invariant probability on these products, the two
compact expanding groups of \(T_r^{-m}T_s^n\) in the third case
above have independent conditional laws **inside** their joint
compact orbits. More precisely, for \(E=V_r\), \(F=U_s\), write
\(\lambda_{E,j,x}\) for the pullback to \(E_j\) of the conditional
probability on \(xE_j\), using \(x\) as the base point. Use the
analogous notation for \(F\), with the defining transformations
\(T_r^{-1}\) and \(T_s\) in the two cases.
The following strengthens the Lusin comparison in
[BAEntropy, (4)](Dec30BAEntropy.md#a-factor-constant-on-the-other-expanding-orbits)
by comparing disintegrations inside one joint compact orbit
without passing through an intermediate point on a null set.

Take two typical points \(x,x'=x e' f'\) in the same joint compact
orbit, with \(e'\in E_0, f'\in F_0\).
The map from a point to its conditional probability on \(X\)
over \(E_0\) is a measurable function **of its \(E_0\)-orbit**.
More usefully, use the map on \(X/E_0\) giving the conditional
law in \(E_0\) relative to a Borel section of that quotient.
On a Lusin compact set of arbitrarily large measure in the quotient
both the section and this law are continuous. At simultaneous
visits to such a set under negative \(T_s\)-times, the two orbits
approach one another because the \(F\)-displacement contracts.
One may impose simultaneous visits of the points themselves to a
fixed compact set as well. Passing to limits the actual points
differ by the limit of the transformed \(e'\), and the section
values coincide. Thus their based \(E_0\) laws approach equality
after left translation by this transformed \(e'\).
Pull back by the isometries of \(E_0\) under \(T_s\), using a
bi-invariant metric on the compact group preserved by those
isometries. It follows exactly that
\[
                \lambda_{E,0,x'}=(L_{(e')^{-1}})_*
                                      \lambda_{E,0,x}.
\]
This argument compares any two points in the same product orbit
on a single conull set, using the compact visits of each with
frequency \(>3/4\). Conditional disintegration on joint orbits
therefore gives a product of the individual laws based at a
typical point.

Consequently, writing \(c_\mu(T_r^{-1},V_r)\) even when the real
translations expand under \(T_r^{-1}\), the rate identity gives
\[
 h_\mu(T_r^{-m}T_s^n)
    = m c_\mu(T_r^{-1},V_r)+n h_\mu(T_s)
       \qquad(s^n>r^m).                                           \tag{3}
\]
For linear systems the first term is \(m h_\mu(T_r)\).
The finite orbit labels here just distinguish cosets of
\(E_{-m} F_{-n}\) in \(E_0 F_0\). Use the product conditional
law and the chain rule to compute their conditional entropy.

## Transferring a zero relative rate to individual coordinates

Write \(\lambda\) for the joint linear projection of an
\(S\)-invariant probability \(\mu\) on the product. Suppose
\[
                  h_\mu(T_s)=h_\lambda(T_s)\quad(s\in S).          \tag{4}
\]
Then the same equalities hold upon projecting both systems to
any sublist, in particular to a single affine coordinate.

Indeed \(V_r\) has only linear entries. A compact orbit on the
full system projects bijectively onto its linear orbit, by
freeness. Put \(\mathcal H=\mathcal H_0^{V_r}\) and let
\(\mathcal H^0\) denote the analogous sigma algebra on the linear
system, pulled back. Choose the \(V_{r,-1}\) coset label \(J\)
by pulling it back from the linear system. Thus
\[
 c_\mu(T_r^{-1},V_r)=H(J\mid\mathcal H)
                   \le H(J\mid\mathcal H^0)=h_\lambda(T_r).
\]
By (3), (4) and \(h_\mu(T_r^{-m}T_s^n)\ge
h_\lambda(T_r^{-m}T_s^n)\) for a different \(s\) and sufficiently
large \(n\), equality holds. The same computation of the
conditional \(a\)-step label entropy gives equality for all
lengths \(a\). Hence the conditional laws of the full linear
point given \(\mathcal H\) and \(\mathcal H^0\) are identical.
Indeed equality in the conditioning inequality identifies the
conditional probabilities of every finite-step label, which
together with \(\mathcal H^0\) generate the linear sigma algebra.

Let \(\mu_i,\lambda_i\) be the projections to a sublist and let
\(\mathcal C_i,\mathcal C_i^0\) be the corresponding pulled-back
factor sigma algebras. On each compact \(V_r\) orbit the full
sublist point is determined by the sublist linear point, since
the displacements are pure upper linear and their action on the
linear sublist is free. The identification is measurable by orbit
sections and compactness. Thus
\(\mathcal H\vee\mathcal C_i=\mathcal H\vee\mathcal C_i^0\).
Using (2) for the relative rate, followed by the conditional law
equality, gives
\[
 \begin{split}
 h_\mu(T_r^{-1}\mid\mathcal C_i)
   &\ge H(J\mid\mathcal H\vee\mathcal C_i)
     = H(J\mid\mathcal H^0\vee\mathcal C_i^0)
     = h_\lambda(T_r^{-1}\mid\mathcal C_i^0).
 \end{split}
\]
Apply (1), invariance of entropy under inverse and (4) to obtain
\(h_{\mu_i}(T_r)\le h_{\lambda_i}(T_r)\). The factor inequality
gives the reverse. No general subadditivity assertion for entropy
of commuting transformations is needed here.

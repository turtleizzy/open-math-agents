# Weak homogeneous rates suffice for affine counting

This paper lemma extends the multiplier argument in
[Tail](Dec30SCritTail.md) and [LCAffine](Dec30LCAffine.md).
It also gives a shorter route from their homogeneous estimates
to affine separation. It uses the elementary prime counts from
[BAInert](Dec30BAInert.md#dyadic-intervals).

Use the notation of [Digits](Dec30SCritDigits.md) for a single
row with nonrepresented level \(n\), its affine classes
\(\mathcal C(q)\), minima \(M(q)\), and primitive gradient lines
at **all** primes. Let \(\Lambda(q)\) be the corresponding
unimodular line lattices, with logarithmic gap \(G(q)\) as in Tail.
The real minimum of the dual is at least \(\exp(-G(q)-O(1))\).
The affine difference lattice normalized by \(q^{-4/3}\) contains
\(\Lambda(q)^*\) with index bounded in terms of \(n\), by
[Finite](Dec30SCritFinite.md#uniformity-of-the-observation-step).
All constants may depend on \(n\).

Use fair bits on primes \(p\nmid3n\), independent of the base
and all other random multipliers. A bit prime may divide the
base. Write
\[
       H(q)=\log(q^{4/3}/M(q)),\qquad F(h)=\Pr(G(q)\ge h),
                \qquad f(h)=\Pr(H(q)\ge h).
\]
Use moduli tending to infinity uniformly, so \(M(q)>0\).

## Counting matches of distinct labels

In a dyadic band of \(d\asymp e^s/s\) available prime bits,
freeze the other choices. Write the modulus at a vertex as
\(q=b\prod_{p\in I}p\). At a fixed vertex \(q'\) consider the
labels
\[
             Z\in\mathcal C(q'),\qquad \|Z\|\le(q')^{4/3}.
\]
Use maximum norm for labels. A currently inactive prime matches
a label if \(Z\in\mathcal C(q'p)\), equivalently if
\(Z\in\mathcal C(bp)\) since the classes intersect by lcm.

For two different labels the common matches number at most
\[
                         O((1+G(q'))/s).                         \tag{1}
\]
Indeed their difference \(V\) belongs to the integer difference
lattice \(\Gamma\) at \(q'\). For each common match \(p\),
\[
                             V\in p\Gamma .
\]
To see this, write \(V=q' p w\) by residue agreement and use
\(q'p\mid3J(T(q'p))\cdot w\), where \(T\) is any row giving
the classes. Reducing modulo \(q'\) proves \(q'w\in\Gamma\).
This works even if \(p\mid b\). Consequently the product of
the common match primes divides \(V\) in \(\Gamma\) by expressing
it in a lattice basis. That product is \(O(\exp G(q'))\), using
the lower bound on the normalized lattice minimum. This proves
(1).

In particular suppose \(G(q')\le h/8\), \(s=o(h)\), and
\[
                           e^{s/3}/h\longrightarrow\infty .
\]
Only \(O(e^{s/3})\) labels can have at least \(d e^{-s/3}\)
inactive matches. Indeed if there are \(l\) such labels with
match sets of total size \(U\), Cauchy–Schwarz on the degrees
of the \(d\) primes gives
\[
             U^2/d\le U+O(l^2 h/s),\qquad U\ge l d e^{-s/3}.
\]
The error is \(o(U^2/d)\) by the displayed hypothesis.
We will also use a variant with threshold \(d e^{-\sigma s}\)
for any fixed \(0<\sigma\le1/3\). It suffices then that
\(e^{(1-2\sigma)s}/h\to\infty\), and the bound becomes
\(O(e^{\sigma s})\). The implied constant may depend on the fixed level.

## An affine inequality with an arbitrarily small positive rate

Suppose for \(h\le K\) and \(h\) sufficiently large there is
a homogeneous bound
\[
                              F(h)\le e^{-\beta h}                \tag{2}
\]
for some fixed \(0<\beta<1\). Assume available bit bands as above
at each scale, with a fixed \(\sigma\) as in the variant, and
\(s=o(h)\). We give the details for
\[
 s=(1+\eta)\log h,\qquad
       L=\min(h^{1+\eta/4},K),\qquad 0<\eta<1/4 ,
\]
using all primes in \([e^s,2e^s]\) and taking
\(\sigma=\eta/8\). Other bits outside that band are frozen
in each count. We have \(d\asymp h^{1+\eta}/s\).
There is \(b_0>0\), depending just on \(\beta,\eta\), such that
for \(a\in[b_0/4,b_0]\),
\[
 f(h)\le
       e^{-a h+O(h/s)}+ e^{a(L-h)+O(L/s)} f(L).                    \tag{3}
\]
One can take \(b_0=\beta\sigma/100\).

Here is the count. Vertices with fewer than \(d/4\) active bits
have fraction \(e^{-\Omega(d)}\). For the others with \(H\ge h\)
choose one minimizer. If it has at least
\(R=\lfloor d e^{-4as/3}\rfloor\) inactive matches, add
\(t=\lceil3(L-h)/(4s)\rceil\) of them. We have \(R\gg t\)
with ratio tending to infinity for \(t>0\).
The same label gives \(H\ge L\), and the reverse degree over
the forward degree is at most
\(\binom dt/\binom Rt\le\exp(a(L-h)+O(L/s))\).
The ceiling costs \(O(s)\), included in this error.

Otherwise, remove \(k=\lfloor3h/(4(s+1))\rfloor\) active bits.
At the destination \(q'\) the same label has size at most
\((q')^{4/3}\). There are at least \(\binom{\lfloor d/4\rfloor}k\)
possible destinations per source. For any one label with an
incoming source its number of currently inactive matches at
\(q'\) is below \(R+k\). Any possible source for that label
adds only matched bits. We bound the reverse degrees divided
by the displayed lower bound, averaged over all destinations
and all frozen choices.

1. If \(G(q')>\sigma h/4\), use the crude ratio
   \(\binom dk/\binom{\lfloor d/4\rfloor}k\le8^k\).
   By (2) the resulting cost is at most
   \(\exp(-\beta\sigma h/4+O(h/s))\).
2. Otherwise labels with at least \(d e^{-\sigma s}\) inactive
   matches cost at most
   \[
       O(e^{\sigma s})\,
         \binom{R+k}k\big/\binom{\lfloor d/4\rfloor}k
                   \le e^{-a h+O(h/s)}
   \]
   by (1) and its counting consequence.
3. The number of remaining labels is
   \(O(\exp(\sigma h/4))\)
   by [the deterministic count](Dec30SCritTail.md#iteration-and-use-in-power-windows),
   using the bounded index in the difference lattice. Each label
   costs at most \((8 e^{-\sigma s})^k\), giving a total
   \(\exp(-\sigma h/2+O(h/s))\).

These estimates give (3).
The removal argument uses the exponential bound (2) only for
the destinations of the first case. In particular no sharp
truncated moment is needed.

## Large initial thresholds at sublinear cost

Fix \(0<\delta<1/4\) and take \(\eta=\delta/4\).
Let \(T\to\infty\), \(K=T^{1-\delta}\), and use fair bits on
all good primes up to \(2K^{1+\eta}\). Their total logarithmic
cost is \(O(K^{1+\eta}\log K)=o(T)\).
Suppose
\[
                    G(q)\le K/10                                 \tag{4}
\]
everywhere in this cube. We claim (2) up to \(K\) for some
fixed \(\beta>0\).

Use the proof of
[Tail, (3)](Dec30SCritTail.md#one-step-in-the-tail-estimate)
with \(s,L\) as above and the threshold
\(R=\lfloor d e^{-a s}\rfloor\). For
\(a\in[\eta/100,\eta/10]\) this exceeds \(L/s\) by a factor
tending to infinity. The same weak, strong and reverse moves
give
\[
         F(h)\le e^{-a h+O(h/s)}
                            +e^{a(L-h)+O(L/s)} F(L).               \tag{5}
\]
For the weak case \(\lceil4L/s\rceil\) moves are available and
cost \(\exp(O(L/s))\). For the strong case take
\(\lceil(L-h+2)/s\rceil\) moves, and in the reverse case take
\(\lfloor(h-1)/(s+1)\rfloor\). Their degree ratios are as
in Tail, replacing its \(O(\sqrt h)\) and \(O(L/\sqrt h)\)
by \(O(h/s)\) and \(O(L/s)\) respectively. The exceptional
binomial tails again cost \(e^{-\Omega(d)}\).

We recall the iteration for (3) and (5). Suppose the upper
threshold bound has rate \(b\), starting with \(b=\eta/10\)
for (5) using \(F(K)=0\), or \(b=b_0\) for (3) assuming
\(f(K)\le e^{-b_0K}\). Take \(a=b-C/s\) with \(C\) sufficiently
large relative to the error constants. The lower threshold
bound follows with rate \(b-3C/s\). The accumulated loss from
a starting threshold \(h\) to \(K\) is at most
\[
        \frac{3C}{(1+\eta)\log h}
             \sum_{j\ge0}(1+\eta/4)^{-j},
\]
tending to zero with \(h\), uniformly in \(K\). Thus all
parameters stay in the indicated ranges for sufficiently large
\(h\), proving (2), say with \(\beta=\eta/20\). With the affine
starting estimate, this also gives \(f(h)\le e^{-b_0 h/2}\).

To start the affine estimate, suppose additionally that the
moduli have logarithm \(O(T)\), and include one independent
uniform prime from \([e^{K/4},2e^{K/4}]\) among the frozen
multipliers. Suppose (4) also holds before adding that prime.
Conditional on the other choices, a label with \(H\ge K\)
after the prime has normalized size \(O(e^{-2K/3})\) at its
parent, so must be a fixed parent minimizer by the homogeneous
bound. Its cubic discrepancy from \(n\) is nonzero, with log
absolute value \(O(T)\) by the elementary quadratic upper bound
on parent representatives from CRT. The square of the extra
prime divides this discrepancy. The elementary dyadic prime
count gives \(f(K)\ll T e^{-K/4}\le e^{-K/8}\) eventually,
as required.

This argument uses no upper bound on the input affine
representatives beyond membership in their congruence classes.

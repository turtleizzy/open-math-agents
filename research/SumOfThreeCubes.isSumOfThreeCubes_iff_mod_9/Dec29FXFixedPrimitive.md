# Pairwise common divisors in the fixed coefficient theorem

For \(n,h\ne0,\ 4n\ne h^3\) satisfying the criterion of
[FixedCoefficient](Dec29FXFixedCoefficient.md), the solutions of
\[
       z^3+hQ(X)=n,\qquad F(X)\equiv h\bmod m,\qquad X=x+\omega y
\]
with the height bounds (3) of that note can also be required to satisfy
\[
                 \gcd(x,y)+\gcd(y,z)+\gcd(z,x)\ll_{n,h}1.
\]
In particular this strengthening is available for the entire
family of pair-sum obstructions in [FixedGap](Dec29FXFixedGap.md).
The point of the argument is that the polynomial chart used
there has finite geometric fibres, including over the axes.

## Finite fibres of the chart

Use the fixed \(a,e,k\) and variables \(d,b\) from
[FixedOne](Dec29FXFixedOne.md), with the changes for \(h\)
in [FixedCoefficient](Dec29FXFixedCoefficient.md). In particular
\(ak\ne0,\ n-3k=a^3\). Work over the algebraic closure in
characteristic zero. Fix an output \(z,X\), so the edge \(C_0\)
is also fixed. When \(d=0\) the polynomial (7) in FixedOne
gives \(u=v=-a,\ w=a^2(b+1)\), so that \(z\) is a nonconstant
quadratic in \(b\), allowing only finitely many preimages here.

For \(d\ne0\) the pair \(u,v\) determines \(d,b\). Denote the
split coordinates of \(z+P_0\) by \(p,r\) and those of \(T\)
by \(f,g\), in the order of \(\omega,\omega^2\). Put
\[
        S=p+r=2z+u+v,\quad M=pr,\quad
        (A,B)=C_0/k+k(2+\omega)
\]
where the last expression is read in split coordinates. Then
\[
  pf=A,\qquad rg=B,\qquad fg=k(S-3z),\qquad
  3uv=S^2-3zS+3z^2-M.                                             \tag{1}
\]
The last identity follows using \(p-r=(\omega-\omega^2)(u-v)\).
Also \(uv\) is a fixed linear form in \(f,g\).
The pair \(p,r\) determines \(u,v\).

If \(AB\ne0\), \(M=AB/(k(S-3z))\). If there were a curve
of preimages, \(S\) would be nonconstant, since \(S,M\)
determine \(p,r\) up to interchange. On a smooth projective
model take a place over \(S=3z\), with \(S-3z\) of positive
order \(j\). Then \(M\) has order \(-j\), and \(p,r\)
both have order \(-j/2\), since their sum is regular and
their product has a pole. Thus \(f=A/p,\ g=B/r\) are regular,
whereas the last equation of (1) forces \(uv\) to have a
pole. This is impossible.

Suppose \(AB=0\). On the part with \(M\ne0\) one has \(S=3z\).
If \(p\) varies with \(r=3z-p\), then \(f=A/p,\ g=B/r\)
tend to zero at \(p=\infty\), but \(uv\) in (1) has a pole.
Thus only finitely many \(p\) occur. On \(p=0,\ r\ne0\) put
\(S=r\). If \(B=0\), also \(g=0\) and \(S=3z\).
Otherwise \(g=B/S\) and \(f=k(S-3z)S/B\). Thus
\(f=(1-\omega^2)uv+\omega^2g\) cannot be an identity in
\(S\), since \(g\) has a pole at zero and \(uv\) is polynomial
by (1). The case \(r=0,\ p\ne0\) is symmetric, and \(p=r=0\)
already fixes \(u,v\). This proves finite fibres in every case.

## The sieve

Any two output coordinates vanishing fixes the third up to
finitely many possibilities by \(z^3+hQ(X)=n\). The finite-fibre
proof gives for each pair of coordinate polynomials \(U,V\)
in \(d,b\), after clearing fixed denominators, a nonzero
\(R_{U,V}(b)\in\mathbf Z[b]\) in the ideal they generate.
Indeed they are coprime over \(\mathbf Q(b)[d]\), so clear
denominators in a Bézout identity there. There is in the same
way a nonzero polynomial in \(d\) in the ideal. Hence outside
a fixed finite set of primes the number of common zeros
modulo \(p\) is bounded independently of \(p\). For every
\(b\bmod p\) no pair can vanish identically in \(d\),
by the polynomial in \(d\) alone. Write \(R\) for the product
of the three polynomials in \(b\).

Enlarge the final exceptional set \(S_1\) of the chart by
all necessary fixed primes, including those smaller than
a sufficiently large constant. At added primes we already
have smooth local points by the large-prime lemma. At all
primes of this enlarged set one can perturb the smooth
local arc to avoid the finitely many simultaneous pair zeros
in characteristic zero, keeping \(\partial_d H\ne0\), where
\(H=F(X)-h\). Then shrink the fixed open conditions to
bound the pairwise common valuations there, and choose the
fixed precision offsets large enough for this bound to persist
on passing to congruences.

For every remaining prime of \(m\), exclude the bounded
number of simultaneous zeros when counting the points in
(10) of FixedOne. The estimates are unchanged. Choose \(b\)
by the short interval argument of that note, deleting also
the finitely many integer roots of \(R\). This is possible
since the weight at one integer is at most \(m^{o(1)}\) and
the interval length includes a factor \(m^\delta\). Thus
\(R(b)\ne0\) and \(|R(b)|\ll_{n,h,\delta}m^{O_{n,h,\delta}(1)}\).

It remains to choose \(d\) in the prescribed progression
with step \(O_{n,h}(m)\). At every prime outside the enlarged
exceptional set and not dividing \(m\), the simultaneous
vanishing of a pair requires \(p\mid R(b)\). For each of
these primes exclude at most a fixed number \(C\) of residue
classes of \(d\), using the polynomials in \(d\) alone.
The primes are larger than \(C\). If there are \(s\) such
primes, the allowed density is at least \((C+1)^{-s}\).
The error from inclusion-exclusion in an interval of indices
is at most \((C+1)^s\), by CRT. Since \(s!\le |R(b)|\),
one has \(s=o(\log m)\). Thus \(1\le|d|\ll_{n,h,\delta}
m^{1+\delta}\) suffices. Taking \(\delta\) small compared
to \(\epsilon\) preserves (3) of FixedCoefficient, proving
the claim.


## Formal scope

[FixedPrimitive](Dec29FXFixedPrimitive.lean) checks the split
coordinate identities used in (1), the edge identity, and the
formula on the line \(d=0\). Its printed axioms are within
\(\mathrm{propext}\), \(\mathrm{Classical.choice}\) and
\(\mathrm{Quot.sound}\). The geometric proof of finite fibres,
the sieve and the global assertion remain on paper.

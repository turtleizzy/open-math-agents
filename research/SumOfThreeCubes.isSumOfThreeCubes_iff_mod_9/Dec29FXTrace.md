# A positive coefficient test for cube eigenvalues

Let \(a,b,c\) be any integers, and write
\[
 n=a+b+c,\qquad e=ab+bc+ca,\qquad v=abc.
\]
A gcd always denotes the nonnegative generator, with \(\gcd(0,0,0)=0\).
For an arbitrary monic integral cubic \(X^3-nX^2+eX-v\), define
\(W(n,e,v)\) to be 1 if the following hold, and 0 otherwise.

* \(v=h^3\) for an integer \(h\).
* Both \(\gcd(n^2,e,h^2)\) and \(\gcd(e^2,nh^3,h^4)\) are sixth powers of nonnegative integers.

Then
\[
 W(a+b+c,ab+bc+ca,abc)=
 {\bf1}_{a\ \mathrm{cube}}{\bf1}_{b\ \mathrm{cube}}{\bf1}_{c\ \mathrm{cube}}.
\]
All three signs, repeated entries and zeros are allowed.
This gives an exact test on integral matrices which needs no average over
off-diagonal entries in any triangular block.

[Content identities](Dec29FXContent.lean) and
[coefficient test](Dec29FXSieve.lean) are Lean proofs, with the coefficient
test stated as a proposition rather than its indicator. The matrix application,
local interpretation and finite Fourier computations below are paper arguments.
The existence question for the full signed three-cubes conjecture remains open.

## Proof of the test

Assume \(abc=h^3\), and put \(g=\gcd(a,b,c)\), \(G=\gcd(ab,bc,ca)\). Then
\[
 \gcd(n^2,e,h^2)=g^2,\qquad
 \gcd(e^2,nh^3,h^4)=G^2.
\]
Indeed the case \(g=0\) is immediate. Otherwise \(g^3\mid h^3\) implies
\(g\mid h\), and homogeneity reduces the first equality to \(g=1\).
A prime dividing the left side would divide all three coefficients
\(n,e,v\). The reduction of the polynomial would be \(X^3\), forcing
all three inputs to be 0 modulo that prime. This proves the first equality.
Apply it to \(ab,bc,ca\) to get the second, since their product is \((h^2)^3\)
and their second elementary symmetric function is \(nh^3\).

For \(abc\ne0\), order the three valuations at each prime as \(i\le j\le k\).
Then \(g,G,|abc|\) have valuations \(i,i+j,i+j+k\). All three valuations are
multiples of 3 if and only if \(i,j,k\) are. If one input is 0, use the same
argument with the two remaining inputs and their gcd and product. If two
inputs are 0, their common gcd with the third is the absolute value of the third.
This proves the test.

## Local interpretation and block products

For any monic integral cubic, \(W=1\) if and only if, for every prime \(p\),
each nonzero root in \(\overline{\mathbb Q}_p\) has valuation in \(3\mathbb Z\),
where \(v_p(p)=1\). To check this when \(v\ne0\), order the valuations as
\(i\le j\le k\), allowing fractions, and put \(r=v_p(v)=i+j+k\).
Then
\[
 2i=\min\{2v_p(n),v_p(e),2r/3\},
 \qquad
 2(i+j)=\min\{2v_p(e),v_p(n)+r,4r/3\}.
\]
All terms on the first right side are at least \(2i\). Equality holds in the
first entry if \(i<j\), the second if \(i=j<k\), and the third if all three
are equal. Apply the same proof to the three pairwise products for the second
formula. If \(v=h^3\), the right sides are the valuations of the two gcds.
Conversely valuations in \(3\mathbb Z\) force every valuation of \(v\) to be
a multiple of 3, hence \(v\) is a signed integer cube. When \(v=0\) and
\(e\ne0\), the two finite valuations satisfy \(2i=\min\{2v_p(n),v_p(e)\}\)
and \(i+j=v_p(e)\). The same conclusion follows. For \(e=v=0\) it is immediate.

In particular this test is multiplicative on block triangular matrices. The
test on a linear factor \(X-a\) is that \(a\) be a cube. On a quadratic
\(X^2-tX+d\) it is that \(d\) be a cube and \(\gcd(t^2,d)\) be a sixth
power. This follows from the formula for the two finite valuations just given
and also covers \(d=0\).

## Exact contribution at the cusp

Write \(W(A)\) for the indicator on the characteristic polynomial of an
integral \(3\times3\) matrix. It is invariant under conjugation. Put
\(a_y=\operatorname{diag}(y,1,1/y)\), and let \(C_n(H,y)\) be the sum of \(W(A)\)
over integral matrices of trace \(n\) with
\(\|a_y^{-1}A a_y\|_{\max}\le H^3\). For \(H\ge1\), \(y>H^3\), this equals
\[
 (2\lfloor H^3y\rfloor+1)^2(2\lfloor H^3y^2\rfloor+1)
 \#\{(x_1,x_2,x_3)\in\mathbb Z^3:\ |x_i|\le H,\ \sum x_i^3=n\}.
\]
Indeed the three strictly lower entries vanish by size. The three upper
entries can be chosen freely, and each allowed diagonal is obtained uniquely
by cubing the three coordinates. Thus positivity in this region would suffice.
Positivity on unrestricted matrices gives no such conclusion. Every matrix
of determinant 1 passes, and companion matrices of
\(X^3-nX^2-(n+3)X-1\) give nonsplit examples for every integer \(n\).
The only possible rational roots are \(\pm1\), and neither is a root.

## The first block and a finite Fourier identity

In a \(1+2\) block triangular matrix of trace \(n\) with the linear entry
\(z^3\), set \(m=n-z^3\). A quadratic block of determinant \(\ell^3\)
passes precisely when \(\gcd(m^2,\ell^3)\) is a sixth power. It splits
integrally precisely when
\[
 D=m^2-4\ell^3
\]
is an integer square, since a square root then has the same parity as \(m\).
The following complete-sum formula concerns the square test alone.

Let \(p>3\) be prime, \(e_p(t)=\exp(2\pi i t/p)\), and \(\chi\) be the
quadratic character of \(\mathbb F_p\) with \(\chi(0)=0\). All variables in
the following sums range over that field. Set
\[
 C(k,v)=\sum_{x,y}e_p(k(x^3+y^3)+vxy),\qquad
 S(k,v)=\sum_{m,\ell}\chi(m^2-4\ell^3)e_p(km+v\ell).
\]
For \(k\ne0\),
\[
 S(k,v)=
 \chi(-3)e_p\big(v^3/(27k^2)\big)\overline{C(k,v)}
 -(1+\chi(-3))p.
\]

For \(\ell\ne0\), the number of ordered pairs with \(xy=\ell\),
\(xy(x+y)=m\) is \(1+\chi(m^2-4\ell^3)\), by the quadratic formula.
At \(\ell=0\) the actual count is \((2p-1){\bf1}_{m=0}\), while
\(1+\chi(m^2)=2-{\bf1}_{m=0}\). Summing against the additive character yields
\[
 S(k,v)+2p=\sum_{x,y} e_p(kxy(x+y)+vxy).
\]
Put \(s=x+y\), \(r=x-y\), \(f(s)=(ks^3+vs^2)/4\),
\(\eta=v^3/(27k^2)\). The last phase is
\(f(s)-(ks+v)r^2/4\). Substitute \(s=-t-2v/(3k)\), giving
\[
 \eta-f(t)+(3kt-v)r^2/12.
\]
The phase for \(\overline C\), in sum and difference variables, is
\(-f(t)-(3kt-v)r^2/4\). For \(3kt-v\ne0\), the two quadratic sums
over \(r\) differ by the factor \(\chi(-3)\) after removing \(e_p(\eta)\).
This follows by counting square roots, since changing a nonzero quadratic
coefficient by a factor \(b\) multiplies its Gauss sum by \(\chi(b)\).
At \(t=v/(3k)\), we have \(f(t)=\eta\), and both quadratic sums are \(p\).
The exceptional term therefore adds \((1-\chi(-3))p\) on the right before
subtracting \(2p\), proving the formula.

In particular the complete level count \(N_p(n)=\#\{x^3+y^3+z^3=n\}\)
satisfies
\[
 N_p(n)=p^2+\sum_{z,\ell}\chi((n-z^3)^2-4\ell^3)-2p+2p\#\{z:z^3=n\}.
\]
In fact \(xy(x+y)+z^3=n\) has the same count. If \(-3\) is a square mod \(p\),
make the invertible linear change between
\((s^3-sr^2)/4\) and \((s^3+3sr^2)/4\). Otherwise the cube map is bijective,
since a nontrivial cube root of unity would give a root of \(X^2+X+1\) and
hence a square root of \(-3\). There is then exactly one \(z\) for each
pair in either count. Summing the pair count from the preceding paragraph
gives the displayed formula.

The equality of local counts for the two cubics persists over
\(\mathbb Z/p^j\) for \(p>3\). Both gradients vanish modulo \(p\) only at
the origin. Every other solution lifts to \(p^2\) solutions at the next
precision by a nonzero linear equation in three digits. Among triples
divisible by \(p\) at precision \(j\le3\), all are solutions if
\(p^j\mid n\), and none otherwise. For \(j>3\) such triples are impossible
unless \(p^3\mid n\), in which case their count is \(p^6\) times the level
\(n/p^3\) count at precision \(j-3\). Induction now applies.

These local identities alone supply no lower bound for the integer square
test, and do not establish positivity in the deep cusp.

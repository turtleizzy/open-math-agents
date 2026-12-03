# Which cubic fields support an integral conjugate tangent at a hard level?

Write \(n=3k\) with \(3\nmid k\). Let \(C/\mathbb Q\) be a cubic field. We ask for a nonzero integral direction \(\alpha\) and an integral endpoint \(\gamma\) in \(C\) satisfying
\[
 \operatorname{Tr}(\alpha^3)=\operatorname{Tr}(\alpha^2\gamma)=0,\qquad
 \operatorname{Tr}(\gamma^3)=3k.
\]
The conjugates give a boundary point and an affine point on its tangent hyperplane. The direction may always be made primitive in \(\mathcal O_C\) by rational scaling.

**Among cubic fields unramified outside two and three, there is exactly one possible field.** It is \(C=\mathbb Q(t)\), \(t^3+3t+2=0\), of discriminant \(-216\). Its integral endpoints occur at exactly those hard levels for which \(k\) is odd or \(8\mid k\). On every remaining hard level this same field supplies an endpoint of exact denominator two. For general cubic fields, the completion at three must still be this particular cubic extension locally. In particular, an integral conjugate tangent at \(v_2(k)=1,2\) needs a ramified prime outside \(\{2,3\}\). Ordinary integral triples on the original equation have no imposed tangent condition.

## The line in the field of discriminant \(-216\)

The cubic \(T^3+3T+2\) has no rational root. Its polynomial discriminant is \(-216\). At three its translate by 1 is Eisenstein. At two the reduction is \(T(T+1)^2\), and the quotient of the difference between the polynomial and \(T(T+1)^2\) by two has value one modulo two at \(T=1\). Dedekind's index criterion gives an integral power basis. Write elements in the unimodular basis \(1,t,t^2+2\). Direct expansion gives
\[
 F(x,y,z)=\operatorname{Tr}\big((x+yt+z(t^2+2))^3\big)/3
 =x^3-6xy^2-12xyz+6xz^2-2y^3+6y^2z+6yz^2+6z^3.
\]
The element \(\alpha=t^2+t+4\) has minimal polynomial \(T^3-6T^2+18T-36\). Thus its first three power traces are \(6,0,0\), and
\[
 \operatorname{Tr}\big((j+i\alpha)^3\big)/3=j^3+6ij^2.
\]
For odd \(k\) use \(j=\pm1\) congruent to \(k\bmod6\). For \(8\mid k\) use \(j=\pm2\) with \(j^3\equiv k\bmod24\). In the other cases \(j=\pm1\) congruent to \(k\bmod3\) gives \(i=(k-j)/6\) of denominator two, and \(\alpha\) is primitive at two. The ordinary conjugate triple may have repeated entries in the scalar specializations \(i=0\).

For necessity at two, put \(Q=(\partial_xF,\partial_yF,\partial_zF)/3\). For a direction \(\alpha=(x,y,z)\) primitive at two with \(F=0\bmod8\), the only possible rows \(Q\bmod8\) are \((0,4,4)\) and \((4,4,4)\). For either row, every \(\gamma\) in its kernel satisfies \(F(\gamma)=0\bmod8\) or \(F(\gamma)\) is odd. These are two finite tables of \(8^3\) entries each. Lean checks the polar identity, both tables and the asserted arithmetic covering of the allowed levels. [Lean certificate](CubicTraceTangentFields.lean)

## The unique completion at three

The normal closure containing all conjugates must have ramification index at three divisible by three, by the integral boundary-contact identity. The inertia group in \(S_3\) then acts transitively on the three embeddings. In particular the cubic completion is totally ramified. This also excludes products of local field factors for the tangent in question. [Boundary-contact identity over a number field](ramified_boundary_tangents.md)

Normalize \(v(3)=3\) in the cubic completion. For any nonzero direction of trace cube zero divide by a power of three so \(v(\alpha)\in\{0,1,2\}\). Write \(e_1,e_2,N\) for the elementary symmetric coefficients. Total ramification gives \(3\mid e_1,e_2\) as rational local integers, since all three conjugates reduce to the same element. By Newton's identity \(N=e_1e_2-e_1^3/3\) is divisible by nine. The norm has \(v_3(N)=v(\alpha)\), so \(v(\alpha)=2\). Every term of \(e_2\) has valuation at least four in the normal closure, using the same valuation on conjugates. Thus \(e_2=9b\) and \(e_1=3a\) with \(a\) a unit, since \(N=9a(3b-a^2)\) has rational valuation two.

The uniformizer \(\pi=3a/\alpha\) consequently has polynomial
\[
 P_h(X)=X^3-(1+h)X^2+3hX-3h,\qquad h=a^2/(3b-a^2)\equiv-1\bmod3 .
\]
All these fields are the same. Let \(u\) be a root of \(P_{-1}=X^3-3X+3\), which is Eisenstein with nonsquare discriminant \(-135\). Its Galois group is \(S_3\), transitive on the ordered pairs of distinct roots. With rational normalization \(v_3(3)=1\), their pairwise separations all have valuation \(1/2\), since \(P'_{-1}(u)=3(u^2-1)\) has valuation one. Now \(P_h(u)=(h+1)(-u^2+3u-3)\) has valuation at least \(5/3\). At least one root of \(P_h\) is closer to \(u\) than either other conjugate of \(u\), since \(5/3>3/2\). Krasner's lemma identifies the cubic fields. The case \(h=-1\) follows directly. The discriminant exponent is three, and the discriminant divided by 27 is a unit square in \(\mathbb Z_3\), as \(-135/27=-5\). The constructed field of discriminant \(-216\) has this same completion by its explicit direction. Conversely its line realizes every unit \(k\) over \(\mathbb Z_3\). [Local field theory and Krasner's lemma](https://websites.math.leidenuniv.nl/algebra/localfields.pdf)

No prime \(p\ne3\) can be totally ramified in a cubic field even admitting the nonzero trace-zero direction alone. Indeed in a totally tamely ramified cubic field with residue degree one choose a uniformizer \(\pi\) with \(\pi^3=pc\), \(c\in\mathbb Z_p^\times\). Starting with any uniformizer, choose \(c\) with the residue of its cube divided by \(p\), then take a cube root of the residual principal unit by Hensel. For \(\alpha=\pi^a v\) a unit \(v\) has \(\operatorname{Tr}(v^3)\equiv3\bar v^3\ne0\bmod p\). Its nonzero trace remains nonzero after multiplication by \((pc)^a\).

## The global field with ramification supported at two and three

At two the remaining possibilities are unramified or a quadratic ramified factor and a rational factor. The latter has discriminant exponent two or three. The condition at three just proved, together with \(D\equiv0,1\bmod4\) for a field discriminant, leaves only \(D=108,-216\). In detail, before imposing the condition at four the possibilities are \(27,108,-216\). The quadratic upper bound at two also follows by evaluating the derivative of a quadratic Eisenstein polynomial at its uniformizer. [Different and ramification bounds](https://websites.math.leidenuniv.nl/algebra/localfields.pdf#page=37)

Here is a short exhaustive calculation independent of field tables. In the real Minkowski embedding, with complex coordinates split into \(\sqrt2\) times their real and imaginary parts, the integer lattice has covolume \(\sqrt{|D|}\). Projection along the primitive element 1 gives a planar lattice of covolume \(\sqrt{|D|/3}\). The shortest squared length in a planar lattice of covolume \(v\) is at most \(2v/\sqrt3\), by taking a shortest vector and a reduced second basis vector. Lift a shortest projected vector to an integer \(\theta\) and translate and change sign so its trace \(s\) is zero or one. The element generates the cubic field, and
\[
 \sum_i|\theta_i|^2\le(s^2+2\sqrt{|D|})/3 .
\]
Consequently its monic minimal polynomial \(T^3-sT^2+tT-r\) has \(|t|\le10\) and \(|r|\le6\), using the arithmetic-geometric mean for the norm. Its polynomial discriminant equals \(D i^2\) with \(1\le i\le7\), by bounding the five discriminant terms using the indicated coefficient box. The kernel-checked finite table eliminates \(108\). At \(-216\) the only irreducible possibilities up to negating the root are \(T^3+3T+2\) and \(T^3-3T+6\). In the field of the first, \(-t^2-2\) is a root of the second. This proves uniqueness. [Bounded enumeration and root change](CubicTraceTangentFields.lean)

## A finite test across all fields for bounded linear slope

Let \(\beta\) complete a primitive \(\alpha\) to a basis of \(\{\eta\in\mathcal O_C:\operatorname{Tr}(\alpha^2\eta)=0\}\), and define \(A=\operatorname{Tr}(\alpha\beta^2)\), \(B=\operatorname{Tr}(\beta^3)/3\). Then every integral tangent endpoint is \(i\alpha+j\beta\), with normalized target \(k=Aij^2+Bj^3\). The trace ideal at three is contained in \(3\mathbb Z_3\), so \(3\mid A\) and \(B\) is integral. Define \(g>0\) to generate the image \(\operatorname{Tr}(\alpha^2\mathcal O_C)\). In a basis \(\alpha,\beta,\eta\) with \(\operatorname{Tr}(\alpha^2\eta)=g\), the trace pairing weighted by \(\alpha\) has first row \((0,0,g)\) and middle diagonal entry \(A\). Its determinant gives
\[
 -g^2A=N(\alpha)D .
\]
In particular \(A\ne0\).

For \(p\ge5\) ramified, the type must be a rational factor and a tamely ramified quadratic factor. In the residue algebra modulo its radical the trace is \(a+2b\). Writing \((a,b)\) for the residual components of \(\alpha\), the boundary gives \(a^3+2b^3=0\). If either is zero both are zero and \(p\mid A\). Otherwise the tangent equation for \(\beta=(c,d)\) is \(a^2c+2b^2d=0\), giving \(c=(a/b)d\). Hence \(ac^2+2bd^2=0\) too, again \(p\mid A\). Such primes have exponent one in \(D\). At a partially ramified two, the residual trace is the rational component. The boundary makes that component of \(\alpha\) zero, so \(2\mid A\). Together with \(v_3(D)=3\) and \(3\mid A\) these facts give the sharp bound \(\lvert D\rvert\mid36\lvert A\rvert\). Equality is attained by the slope six at discriminant \(-216\).

There is also a finite bound on the direction. If a prime \(\mathfrak p\mid p\) has ramification index \(e\) and different exponent \(d\), trace duality gives
\[
 v_p(g)=\min_{\mathfrak p\mid p}\left\lfloor\frac{2v_{\mathfrak p}(\alpha)+d}{e}\right\rfloor .
\]
Primitivity means \(v_{\mathfrak p}(\alpha)<e\) for at least one \(\mathfrak p\mid p\). This gives \(v_p(g)=0\) at unramified primes, at most one at ramified \(p\ge5\), and at most two at a ramified two. At three the valuation of \(\alpha\) is two and the different exponent is three, giving \(v_3(g)=2\). Thus \(g\mid |D|/3\) and \(\lvert N(\alpha)\rvert\le4 A^2\).

For \(|A|\le H\) it now suffices to list nonzero \(N\) with \(|N|\le4H^2\). After changing the sign of \(\alpha\), its trace \(s>0\) is a multiple of three dividing \(N\), by the Newton identity. Its minimal polynomial is \(T^3-sT^2+(s^2/3+N/s)T-N\). Computing the full integer basis, the content of its trace row, and the saturated kernel gives the exact slopes and intercepts. At \(H=30\) the entire list that meets a hard level is as follows. The intercept is given up to sign modulo \(|A|\).

| Field discriminant | \(\lvert A\rvert\) | \(\pm B\bmod\lvert A\rvert\) |
| ---: | ---: | ---: |
| \(-216\) | 6 | \(\pm1\) |
| \(-216\) | 12 | \(\pm1\) |
| \(-135\) | 15 | \(\pm5\) |
| \(-135\) | 15 | \(\pm7\) |

For squarefree \(k\) one must have \(j=\pm1\). Thus among even squarefree hard \(k\), slopes up to 30 work exactly for \(k\equiv5,7,8,10\bmod15\). The bounded-slope enumeration uses exact number-field arithmetic in PARI. The local field, lattice and trace-duality deductions are written proofs. Lean verifies the finite short-polynomial enumeration, tangent formula and residue calculations. [Exact slope enumeration](cubic_trace_tangent_slopes.gp) · [Lean certificate](CubicTraceTangentFields.lean)

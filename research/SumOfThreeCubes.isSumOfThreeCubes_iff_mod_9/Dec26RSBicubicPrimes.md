# Three times a prime, with simultaneous control of the input denominator

Use the notation and the recognition procedure of [Exact denominator removal](Dec26RSBicubic.md). This note is an argument on paper.

**Theorem.** Let \(M\) be a positive multiple of \(9\). Choose any two units \(\gamma,\delta\bmod M\) with \(\delta\equiv\pm1\bmod9\). Fix any two proper Zariski closed subsets of \(\mathbb P^2\). For all sufficiently large \(Y_0\) there are
\[
                        \gg Y_0^{2/3}/(\log Y_0)^C
\]
distinct primes \(\ell\le Y_0\) with \(\ell\equiv\gamma\bmod M\), each with an integer \(d>0\), \(d\equiv\delta\bmod M\), \(d\asymp\ell\), and a primitive input \((u,v,w)\) satisfying
\[
     F(u,v,w)=3\ell d^3,\qquad (d,u)=1.
\]
The recognition procedure succeeds and returns a primitive integral solution \(F(x,y,z)=3\ell\). The input and output directions miss the two prescribed sets respectively. One can take
\(\max(|u|,|v|,|w|)\asymp\ell^{4/3}\) and
\(\max(|x|,|y|,|z|)\asymp\ell^{1/3}\). Constants can depend on all fixed choices. In particular the examples survive arbitrary finite exclusions of prime factors in the source denominator.

The simultaneous control concerns a **specified conversion from the input**. Existence of rational representations with controlled denominators alone holds in much greater generality [by the all-target construction](prime_progressions_uniform.md). The theorem does not yield prescribed individual prime levels.

## The binary cubic

Take \(p\equiv5q\bmod9,\ 3\nmid q\) and write
\[
       \Gamma_{p,q}(r,s)=F(X,Y,Z)/81=N(A,B,p,q)/81 .
\]
This is an integral cubic form in \(r,s\). The three linear forms \(X,Y,Z\) have coefficients divisible by three, and \(X+Y+Z=3spq+Y\) has coefficients divisible by nine. Thus the cubic polynomial in the three divided forms vanishes identically modulo three. We will arrange
\[
          \Gamma_{p,q}(r,s)\equiv\gamma,\qquad AB^2\equiv\delta\pmod M,
\]
with both residues units. By enlarging \(M\) and lifting the units we may assume \(2\cdot23\mid M\).

### At three

Locally take \(q=\epsilon\in\{\pm1\},\ p=\epsilon P,\ P=5+9j,\ r=s=t\). Then
\[
      d=\epsilon t^3 D(j),\qquad \Gamma_{p,q}=t^3 G(j),
\]
where \(D=P(P-1)^2\) and
\[
 G=121+780j+1107j^2-3249j^3-12636j^4-15309j^5-6561j^6 .
\]
Choose \(\epsilon\) so that \(\delta+\epsilon\gamma\equiv0\bmod3\), with arbitrary unit lifts of \(\delta,\gamma\) to \(\mathbb Z_3\). Then \((\delta G-\epsilon\gamma D)/3\) is an integral polynomial reducing to a linear form of nonzero slope modulo three. It has a 3-adic zero by Hensel lifting. Since \(D\equiv-1\bmod9\), the unit \(\delta/(\epsilon D)\) is a cube in \(\mathbb Z_3\). Indeed the cubes of \(1+3\mathbb Z_3\) fill \(1+9\mathbb Z_3\), by lifting \(a+3a^2+3a^3\), and one can change signs. This supplies \(t\). Here \(3\nmid A B (p-q)\) and the hard conditions on \(p,q,r,s\) hold.

### Other primes dividing the modulus

Let \(l\mid M\), \(l\ne3\). Put \(p=bq\), \(A=aB\) over \(\mathbb Z_l\), asking for \(q,a,B,b^2-b+1\) to be units. Then (1) in the companion note is invertible over this ring and
\[
 d=aB^3,\qquad 81\Gamma_{p,q}=B^3 q^3 f(a,b),\qquad
 f(a,b)=9 b(a^3+a(a+1)(1-b))+b^3-6b^2+3b+1.
\]
It suffices to realize the cube classes of \(\delta\) and \(81\gamma\) by \(a\) and \(f(a,b)\) respectively modulo \(l\). Lift \(a,b\) arbitrarily and solve successively for \(B^3,q^3\) in units by ordinary Hensel lifting.

If \(l\equiv2\bmod3\), take \(a=1,b=0\), except at \(23\) where we take \(a=1,b=5\). In the latter case \(b^2-b+1=21\) and \(f(1,5)=-324\) are units. The cube map is a bijection of residue field units.

If \(l\equiv1\bmod3\), \(l\ge31\), choose \(a\) in the desired class with \(f(a,b)\) separable in \(b\). There are at least ten choices before excluding at most eight, since the discriminant is
\[
 729(a^2+a+1)^2(9a^6+14a^5+17a^4+14a^3+10a^2+4a+1).
\]
The smooth projective plane cubic given by \(81\gamma\,y^3=f(a,b)\) has at least \(l+1-2\sqrt l>12\) rational points by the [Hasse–Weil bound](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=220). At most three lie at infinity, three have \(y=0\), and six have \(b^2-b+1=0\). This proves the claim.

For the remaining primes, use \(g=3,2,2\) for \(l=7,13,19\) respectively. The table gives pairs \((a,b)\) realizing the indicated classes, denoted by representatives \(1,g,g^2\). Each entry is checked by substitution and raising units to the power \((l-1)/3\).

| \(l\) | class of \(a\) | \(f\sim1\) | \(f\sim g\) | \(f\sim g^2\) |
|---|---|---|---|---|
| 7 | 1 | (1,0) | (6,1) | (1,6) |
| 7 | \(g\) | (3,0) | (3,1) | (3,2) |
| 7 | \(g^2\) | (2,0) | (5,1) | (5,4) |
| 13 | 1 | (1,0) | (12,1) | (5,1) |
| 13 | \(g\) | (2,0) | (10,1) | (2,1) |
| 13 | \(g^2\) | (4,0) | (4,1) | (6,1) |
| 19 | 1 | (1,0) | (1,3) | (8,1) |
| 19 | \(g\) | (2,0) | (2,1) | (5,2) |
| 19 | \(g^2\) | (4,0) | (4,1) | (4,2) |

## Global parameters

Combine these finitely many local prescriptions by CRT, first taking full parameter residues modulo \(81M\) to account for the division in \(\Gamma\). Choose \(q>0\) once, and then \(p\) arbitrarily large in its class subject to \((p,q)=1\), possible since \(q\) is prime to \(M\). Take \(p>6q\).

We may assume that neither direction map in the two remaining variables \(r,s\) has image inside its excluded set. In fact both maps on the full parameter space are dominant. At \(q=1,\ (p,r,s)=(5,1,1)\), the Jacobian determinants in \(p,r,s\) of \((-U,-V,-W)\) and \((X,Y,Z)\) are respectively \(2451456000\) and \(-1197\), by differentiation. Each projective map depends on \(p,q\) only through \(p/q\) since the coordinate forms have matching degrees. Thus only finitely many ratios can put a full binary family in a given proper closed set.

For the chosen \(p,q\) the binary cubic \(\Gamma_{p,q}\) is irreducible over \(\mathbb Q\). Modulo \(23\) it is a nonzero multiple of
\[
 \Gamma_{5,1}=-9r^3+275r^2s-115r s^2-30s^3,
\]
and the reduction \(-9r^3-r^2s-7s^3\) has no projective root over \(\mathbb F_{23}\). It is primitive. At three the local prescription supplies a unit value. At other primes dividing \(q\) use \(r=0,s=1\), giving \(81\Gamma\equiv-p^6\). Away from \(3q\) use the coefficient \(q^3(q-2p)^3\) of \(r^3\) in \(81\Gamma\), unless \(q=2p\) in the residue field. In that case the coefficient of \(s^3\) there is \(-p(p^2-2pq+3q^2)(p^3-4p^2q+pq^2-3q^3)\), a unit since it becomes \(243p^6\). These arguments give actual unit values at every prime.

Refine the progression of \(r,s\) at primes outside \(M\) dividing \(q(p-q)H\), where \(H=p^2-pq+q^2\). These three factors are pairwise coprime. At primes dividing \(q\) take \((0,1)\), so \(B\) is a unit. At primes dividing \(p-q\) take \((1,1)\), so \(A\) is a unit and \(81\Gamma\equiv9q^6\). At primes dividing \(H\) take \((1,0)\), so \(B=q\) and \(q-2p\) are units. All choices preserve a unit value of \(\Gamma\). The resulting lattice has no fixed prime divisor of the values, since at every unprescribed prime it hits all residue pairs.

At a prime value \(\ell=\Gamma\), the pair \((r,s)\) must be primitive by homogeneity. A prime common to \(A,B\) would then divide \(H\), excluded by the choices. Hence all of (2)–(3) of the companion note hold when \(AB\ne0\).

## Prime values

There is a real open cone with \(A,B,\Gamma>0\), by taking \(A/B>0\) sufficiently small and using \(p>6q\). We can shrink it so both directions miss their excluded sets, with a fixed interior ray on which \(AB\Gamma\ne0\). Choose a primitive integral vector in this cone and a unimodular transformation sending \((1,1)\) to this vector. Use that transformation on the variables in the progression lattice, expressing it in the form of a translate of a scalar multiple of \(\mathbb Z^2\) in the new basis.

Apply [Heath-Brown and Moroz, Theorem 2 and the passage from Theorem 2 to Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Af9bbed32-c170-427e-b683-8fd72a426827/files/m98f5c889f0f41496bdbd5f3cfca2b711#page=2). The transformed binary cubic remains primitive and irreducible. No division by any fixed content is needed because no prime divides all translated values. The theorem counts **distinct primes** represented when the two free integer variables are in \((R,R(1+(\log R)^{-c})]\) for a suitable fixed \(c>0\), giving \(\gg R^2/(\log R)^{1+2c}\). The rays tend to the chosen ray, so \(d\asymp\ell\asymp R^3\) and the claimed upper bounds on the coordinates follow from their degrees. The lower bounds follow from the two three-cube equations. Taking \(R\) a sufficiently small fixed multiple of \(Y_0^{1/3}\) proves the assertion.

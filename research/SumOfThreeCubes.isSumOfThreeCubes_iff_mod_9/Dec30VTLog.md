# Two cubic tests per three degrees of prime support

For a nonzero signed integer \(m\) let
\[
 S(m)=\{p:v_p(m)\not\equiv0\bmod3\},\qquad R(m)=\prod_{p\in S(m)}p .
\]
A unit test at a prime \(r\equiv1\bmod3\) asks if \(m\) is a nonzero
cube modulo \(r\). The tests below retain the [universal sequence](Dec30Monitor.md)
conditions used to produce passing progressions on Pell walks.

**Checked finite theorem.** For any bound \(H\ge1\), any starting bound
and any integer \(k\ge1\), one can choose a universal sequence and an
initial block of length \(t\) such that
\[
 3^t\le C_k H^{2/3+2/(3k)}
\]
and every noncube \(m\) of support \(R(m)\le H\) fails a unit test
in that block. [Log.power](Dec30VTPower.lean) gives this inequality
in integer powers, with an explicit constant depending only on \(k\).
No bound on the absolute value of \(m\) is required.

**All intervals on one sequence, on paper.** A single universal
sequence \(r_0,r_1,\ldots\) can be chosen so that for every noncube
\(m\) passing the \(t\) unit tests starting at index \(k\),
\[
           3^t\ll_\epsilon (1+k)^{4+\epsilon} R(m)^{2/3+\epsilon}
           \qquad(\epsilon>0).                              \tag{1}
\]
The same bound holds if a prime dividing \(m\) first removes the full
power of that prime and then tests the remaining unit. The proof of
(1) is given below. The constants are uniform in \(m,k,t\).
The construction permits very large testing primes.

**Application.** For primitive [toric rows](Dec30NXToric.md)
\(A+B+C=n,\ ABC=D^3,\ D\ne0\), passing a test means that a common
multiplier makes \(A,B\) unit cubes. Then \(AB^2\) is a unit cube.
Its support divides both \(|D|\) and
\[
                        G=\gcd(AB,BC,CA).
\]
[Log.recovers](Dec30VTPower.lean) proves recovery of three integer cubes
from a passing row in the finite theorem with \(G\le H\) or
\(|D|\le H\). The [weighted detector](Dec30WT.md) used a nearly
linear cost in \(G\). Here the power approaches \(2/3\).
The remaining existence problem is to construct a passing row of
sufficiently small support for each needed level. As in the
[smallest-gcd criterion](Dec30VTEarly.md), no theorem below puts the
existing locally passing rows within that range.

## The finite construction

Work in \(\mathbf F_3[X]\). For each prime \(p\le H\), take a
polynomial \(P_p\) with \(P_p(0)\ne0,\ P'_p\ne0\), with the
polynomials pairwise coprime. Put \(e_p=v_p(m)\bmod3\).
For a finite set \(T\) of assigned primes put
\[
 W_T=\prod_{p\in T}P_p,\qquad
 N_T(m)=\sum_{p\in T} e_p P'_p\prod_{q\in T\setminus\{p\}}P_q.
\]
Each coefficient is an additive character on the multiplicative group
of cube classes. With \(T\) all primes up to \(H\), suppose
\(\varnothing\ne S=S(m)\subseteq T\). Then
\(N_T=W_{T\setminus S}N_S\), and \(N_S\ne0\) by reduction modulo
any \(P_p\) in the support. In particular the lowest nonzero coefficient
of \(N_T\) occurs at some degree
\[
                      i<\sum_{p\in S}\deg P_p .
\]
The identity \(N_T F=W_T F'\) with
\(F=\prod_{p\in T}P_p^{v_p(m)}\) shows that this degree is also the
lowest nonzero degree of \(F'\), since both multiplying polynomials
have nonzero constant term. A derivative in characteristic three has
zero coefficients in every degree \(i\equiv2\bmod3\).
Thus sampling degrees \(j+\lfloor j/2\rfloor\) detects the label at
some \(j\) with \(3j<2\sum_{p\in S}\deg P_p\).
See [Log.identity](Dec30VTLog.lean), [Log.visible](Dec30VTVisible.lean)
and [Log.compressed](Dec30VTSlot.lean).

For each sampled coefficient apply [AP.realize](Dec30APRealize.lean)
to all nonzero integers of absolute value at most \(H^2\), using the
preceding prime as the new lower bound. A noncube with \(R(m)\le H\)
can be written \(m=bz^3\) with \(0<|b|\le H^2\) by reducing its
prime exponents modulo three. The characters agree on \(m,b\).
If \(m\) passes the unit test, \(b\) is a cube at that prime.
This gives the required transfer to the finite set. The selected
prefix extends to a universal sequence. See
[Log.detect](Dec30VTCompressed.lean).

For the degree bound write \(l(p)=1+\lfloor\log_3 p\rfloor\),
\(d(p)=l(p)+l(l(p))+2\). At the assignment of \(p\), all previous
polynomials together with \(X\) have total degree at most
\(1+p d(p)<3^{d(p)}\). Take an element of the field of size
\(3^{d(p)}\) outside their roots and use its minimal polynomial for
\(P_p\). This proves \(\deg P_p\le d(p)\).
[Log.marker](Dec30VTMarker.lean) and [Log.assign](Dec30VTAssign.lean)
implement this choice. For fixed \(k\ge1\),
\(k d(p)\le(k+1)\lfloor\log_3 p\rfloor\) outside a finite initial set.
Summation and [Log.budget](Dec30VTBudget.lean) give the claimed cost.

## All intervals by testing at distinct places

This section is a paper proof of (1). Fix a sufficiently large
absolute integer \(C\). Choose distinct monic irreducibles \(B_j\)
over \(\mathbf F_3\) of degrees
\[
 d_j=C+\left\lceil \log_3(j+2)
                +3\log_3(1+\log_3(j+2))\right\rceil,\qquad j\ge0.
\]
These can be chosen with \(\sum_j 3^{-d_j}<1/4\). Indeed the sum
converges before the shift by \(C\). The number of indices with
\(d_j\le e\) is \(O(3^{e-C}/(1+e-C)^3)\) for \(e\ge C\).
To see this put \(h=e-C\) and split at \(\log_3(j+2)=h/2\).
There are at most \(3^{h/2}\) indices below the split, and at most
\(3^h/(1+h/2)^3\) above it. The supply of irreducibles of degree
\(e\) is at least \(3^e/(2e)\) for \(e\ge2\). In a field of order
\(3^e\) the elements of smaller degree belong to proper subfields,
whose union has size at most \(\sum_{a=1}^{\lfloor e/2\rfloor}3^a\).
Every remaining minimal polynomial accounts for \(e\) elements.
Increasing \(C\) therefore leaves at least \(3^e/(4e)\)
irreducibles of every degree \(e\ge C\) unused by the \(B_j\).

Use the field \(K_j=\mathbf F_3[X]/(B_j)\), with distinguished root
\(\alpha_j\). Choose a basis over \(\mathbf F_3\). We will attach a
polynomial \(P_p\) to each rational prime, having no \(B_j\) as a
factor. The \(2d_j\) characters of block \(j\) are the coordinates of
\[
        L_m(\alpha_j),\quad L'_m(\alpha_j),\qquad
        L_m=\sum_{p\in S(m)}e_p\,P'_p/P_p .
\]
Write \(P_p=M_p Q_p\). The irreducible \(M_p\) will divide neither
\(Q_p\) nor any \(P_q\) for \(q<p\). Consequently the largest prime
in \(S(m)\) gives \(L_m\) a nonzero simple pole at a root of its
marker \(M_p\). In particular \(L_m\ne0\).

We first explain why the character specification suffices, then
construct all the polynomials and actual test primes.

### Three degrees from two field elements

Writing \(F=\prod P_p^{v_p(m)}\), one has \(L_m=F'/F\).
If both tested field elements vanish, \(F'(\alpha_j)=F''(\alpha_j)=0\).
The coefficient of \((X-\alpha_j)^2\) in \(F'\) is zero automatically
in characteristic three. Hence the numerator of \(L_m\), written
over the product of its support polynomials, is divisible by \(B_j^3\).
Its degree is strictly less than
\(D(m)=\sum_{p\in S(m)}\deg P_p\).

In an interval of \(t\) tests starting at \(k\), at most two incomplete
blocks are discarded. Each discarded block has length at most
\(2d_{k+t}\). If every test passes, the full blocks consume three
degrees per two tests. Thus
\[
                    t<\tfrac23 D(m)+4d_{k+t}.                 \tag{2}
\]
We will have \(\deg P_p=(1+o(1))\log_3 p\). Consequently for every
\(\delta>0\), \(D(m)\le(1+\delta)\log_3 R(m)+O_\delta(1)\).
The finitely many small primes each contribute at most once.
Also \(4d_{k+t}\le (4+\delta)\log_3(k+t+2)+O_\delta(1)\).
Using \(k+t+2\le(k+1)(t+2)\) and
\(\log_3(t+2)\le\delta t+O_\delta(1)\) in (2), then taking
\(\delta\) small compared with \(\epsilon\), proves (1).

### Turning coordinates into actual primes

Introduce rational primes in increasing order, all primes up to a
large bound \(X_j\) being assigned before block \(j\).
For the \(2d_j\) coordinates use [AP.realize](Dec30APRealize.lean)
successively, taking the test primes above \(X_j\) and the preceding
prime. At each step use all products of the assigned primes with
exponents \(0,1,2\). The coordinate to be realized is an additive
valuation character on these primes, extended by zero on unassigned
primes.

For a chosen test prime \(r\), the cyclic group
\(\mathbf F_r^\times\) admits a character into \(\mathbf F_3\) with
kernel the cubes. On assigned prime products its kernel agrees
exactly with the desired coordinate kernel. Two linear forms on a
finite vector space with the same kernel differ by a nonzero scalar,
including the case of two zero forms. Rescale the actual character so
it agrees on each assigned prime. Retain this normalization. Its value
on every future prime \(p\ne r\) is now fixed by reduction modulo \(r\).
Assign value zero on \(p=r\), which means stripping its own prime power.
The sign of a signed integer has value zero since \(-1\) is a cube.

By (2) each fixed noncube fails tests arbitrarily late, also in the
ordinary sense of being a noncube modulo the test prime, by taking a
tail beyond its prime divisors. The selected primes satisfy the
strong period conditions at each preceding bound. Hence the sequence
is universal.

### Matching the characters chosen before a new prime appears

Consider a prime \(p\) first assigned just before block \(j\).
For each \(i<j\) the earlier actual characters on \(p\) prescribe
arbitrary \(a_i,b_i\in K_i\). Impose
\[
       P_p(\alpha_i)=1,\qquad P'_p(\alpha_i)=a_i,\qquad
       P''_p(\alpha_i)=b_i+a_i^2 .
\]
These are exactly the required logarithmic derivative coordinates.
The three evaluations give a linear isomorphism
\(\mathbf F_3[X]/(B_i^3)\to K_i^3\). The kernel is zero because
\(2\) is invertible and a triple zero forces divisibility by
\(B_i^3\). Both sides have dimension \(3d_i\). The Chinese remainder
theorem therefore specifies one class \(R\) modulo
\(G=\prod_{i<j}B_i^3\), of degree \(D=3\sum_{i<j}d_i\).

If \(j=0\) take \(Q_p=1\). Otherwise, given the marker \(M_p\)
coprime to all \(B_i\), take \(Q_0\equiv M_p^{-1}R\bmod G\)
of degree less than \(D\). We need \(Q_p=Q_0+G E\) with no future
\(B_i\) as a factor. Choose \(E\) uniformly among polynomials of
degree less than \(L\), zero included. Here \(L=L_j\) is a sufficiently
large fixed integer depending only on the block. For \(i\ge j\) with
\(d_i\le L\) the probability of divisibility is \(3^{-d_i}\), of
total sum below \(1/4\). For \(d_i>L\), it is at most \(3^{-L}\)
since distinct \(E\)'s give distinct residues. Only degrees less
than \(D+L\) can matter, as \(Q_0\ne0\). By the bound on the number
of testing places, this second sum is \(O_D(3^D/(D+L)^3)\), less
than \(1/4\) for sufficiently large \(L\). Thus some correction
works, with degree less than \(D+L\).

### Sizes and markers

The correction cap \(A_j=D+L_j\) for \(j>0\), and \(A_0=0\),
is known before any prime assignments. Take increasing integers
\(X_j\) with \(X_{j-1}\ge3^{(A_j+1)^2}\) for \(j>0\).
A newly assigned \(p\) then has \(\deg Q_p\le\sqrt{\log_3 p}\).
Choose \(M_p\) of degree
\[
 e_p^*=C'+\lceil\log_3(p+1)+3\log_3(2+\log_3(p+1))\rceil
\]
with \(C'\) a sufficiently large absolute constant.
This exceeds the correction degree. Exclude the \(B_i\), all previous
markers, and all irreducible factors of previous corrections.
The last two exclusions account for at most
\(p(1+\sqrt{\log_3 p})\) polynomials. The remaining supply before
those two exclusions is at least \(3^{e_p^*}/(4e_p^*)\), which is
larger for all \(p\) by enlarging \(C'\). This achieves both the
required pole and the asymptotic degree. Every earlier selected
coordinate is respected, completing the induction.

## Verification boundary

The Lean 4.33.1 finite results are in `ThreeCubesResearch.VT.Log`.
Their printed axioms are `propext`, `Classical.choice` and `Quot.sound`.
The simultaneous construction on all intervals uses additional paper
arguments. Neither construction proves that a passing row satisfying
the power bound exists at each admissible level.

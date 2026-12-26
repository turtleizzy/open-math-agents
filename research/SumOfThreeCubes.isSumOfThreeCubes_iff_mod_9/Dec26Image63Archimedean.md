# Archimedean size of rational pairs on split prime slices

Let \(X\le p\le2X\) be prime with \(p\equiv4,7\bmod9\). Take any rational pair
\[
                  x^3+y^3=p,\qquad x=a/d,\quad y=b/d,
\]
with positive reduced denominator \(d\). Put \(H=\max(|a|,|b|)\). The following bounds concern **all** pairs, including arbitrary multiples on the elliptic curve. They use no rank or finiteness theorem.

* For any \(\epsilon>0\) and \(1\le B\le X^{3/2}\), the number of these primes admitting a pair with \(H\le B\) is
\[
             \ll_\epsilon X^\epsilon
              \big(X^{2/3}+X^{-1/3}B^{11/12}\big).                    \tag{1}
\]
  Thus \(H>X^{16/11-\epsilon}\) for every pair outside a power-saving exceptional set of primes. This improves the exponent \(4/3\) obtained from the [direct denominator bound](Dec26Image63LeastHeight.md) and \(\max(|x|,|y|)\gg X^{1/3}\).
* Fix \(0<\eta\le1/5\). Apart from \(O_\eta(X^{1-\eta/16})\) primes, every such pair with \(d\le X^{1+\eta/8}\) satisfies
\[
      0<x+y<X^{-1+4\eta},\qquad
      \max(|x|,|y|)> X^{1-2\eta}.                                     \tag{2}
\]
  Thus companions of moderate denominator must have large real size and nearly cancel. The statements allow the possibility of no pairs in the specified range.

The proof is on paper. Its main ingredient is the following elementary estimate for rational approximations to a cubic sequence.

## A cubic counting estimate with a coprimality condition

Fix \(A>0\). Let \(1\le U\le X^A\), \(0<\lambda\le1/4\) and \(\alpha\in\mathbb R\). Count pairs of integers \(U\le u<2U,\ m\in\mathbb Z\) with
\[
          |u^3\alpha-m|\le\lambda,\qquad \gcd(u,m)\le2 .
\]
For every \(\epsilon>0\) their number is
\[
                  \ll_{A,\epsilon} X^\epsilon
                         \big(U^{3/4}+\lambda U\big).                 \tag{3}
\]

To see this let \(L=\lfloor\min(U^{1/4},1/(2\lambda))\rfloor\) and \(e(t)=e^{2\pi i t}\). We can assume \(L\ge2\). The Fejér kernel \(L^{-1}|\sum_{j=0}^{L-1}e(jt)|^2\) is \(\gg L\) for \(\|t\|\le1/(2L)\). For \(S_h=\sum_{U\le u<2U}e(h\alpha u^3)\), the count is therefore at most an absolute constant times
\[
            U/L+\left(L^{-1}\sum_{1\le h\le L}|S_h|^4\right)^{1/4}.
\]
Choose a reduced Dirichlet approximation
\[
      1\le q\le Q=\lfloor U^3/L^3\rfloor,\qquad |6q\alpha-c|\le1/Q.
\]
First suppose \(q\ge L^4\). Two Weyl differences bounded by the geometric sum estimate give
\[
 \sum_{h\le L}|S_h|^4
   \ll LU^3+U\sum_{j\le 4LU^2}\tau_3(j)
                           \min(2U,\|6j\alpha\|^{-1}).
\]
Indeed after the first difference use Cauchy–Schwarz over its shifts, then difference each quadratic sum once. The zero shifts cost \(O(LU^3)\). The linear frequencies are \(6\alpha h k l\) with \(1\le |k|,|l|\le 2U\), and their multiplicities are bounded by four times the ternary divisor function. On a block of \(\lfloor q/2\rfloor\) consecutive integers the fractional parts of \(6j\alpha\) are \(1/(2q)\)-separated by the approximation. Hence the sum of minima on one block is \(O(U+q\log(2q))\). Using the divisor bound and dividing by \(LU^4\) yields
\[
 \frac{1}{LU^4}\sum_{h\le L}|S_h|^4
        \ll_{A,\epsilon} X^\epsilon\left(\frac1U+\frac1q+\frac{q}{LU^3}\right)
        \ll_{A,\epsilon} X^\epsilon L^{-4}.
\]
This gives (3).

For \(q<L^4\), put \(\beta=c-6q\alpha\) and
\[
                  r=c u^3-6q m,\qquad R=8|\beta|U^3+6q\lambda.
\]
Then \(|r|\le R\), \(r\equiv c u^3\bmod q\), and \(|r-\beta u^3|\le 6q\lambda\). The crucial saving comes from both restrictions on \(r\). When \(r=0\), the reduced denominator of \(m/u^3=c/(6q)\) is at least \(u^3/8\) because \(\gcd(m,u^3)\le \gcd(m,u)^3\le8\). It is at most \(6q<6L^4\le6U\), impossible for sufficiently large \(U\).

For a fixed nonzero \(r\), the admissible \(u\)'s lie in an interval of length
\[
               O\big(\min(U,q\lambda U/|r|)\big).
\]
Indeed this follows from the whole range for \(|r|\le12q\lambda\), and otherwise from \(|\beta|U^3\gg|r|\) and the derivative on this interval. There are
\[
                  \ll_\epsilon q^\epsilon\gcd(r,q)^{2/3}
\]
classes \(u\bmod q\) solving the cubic congruence. At a prime power \(\ell^a\Vert q\) dividing \(r\), there are \(\ell^{\lfloor 2a/3\rfloor}\) solutions. If \(v_\ell(r)=j<a\), one needs \(j=3i\), and after taking out \(\ell^i\) there are at most three unit solutions modulo \(\ell^{a-j}\), each giving \(\ell^{2i}\) lifts. This bound on unit cube roots also holds at 2 and 3 by the structure of the unit groups. Multiply the bounds by CRT. Since at most one \(m\) can accompany a given \(u\), summing over the nonzero \(r\) gives
\[
        \ll_{A,\epsilon} X^\epsilon (R+\lambda U).
\]
Here we used
\[
 \sum_{1\le r\le Y}\gcd(r,q)^{2/3}
     \le Y\sum_{d\mid q}d^{-1/3}\le Y\tau(q)
\]
and partial summation for the harmonic weight, with arbitrarily small divisor exponents. Finally \(R\ll L^3+q\lambda\ll U^{3/4}+\lambda U\). This proves (3) in the second case as well.

## Separating the two factors

The reduced numerators \(a,b\) are coprime since \(p\) is cubefree. Write \(Q(a,b)=a^2-ab+b^2,\ v=a-b\). In the first case \(3\nmid a+b\), put
\[
                     s=a+b,\quad M=Q(a,b),\quad t=d.
\]
In the second case \(3\mid a+b\), the valuation of \(Q(a,b)\) at three is one, by primitivity. Therefore \(3\mid d\) and \(9\mid a+b\). Put
\[
                     s=(a+b)/9,\quad M=Q(a,b)/3,\quad t=d/3 .
\]
In both cases \(sM=pt^3,\ (s,M)=1,\ 3\nmid M\). Thus, for positive integers \(u,w\) with \(uw=t\), we have either
\[
       s=u^3,\quad M=pw^3
          \qquad\text{or}\qquad
       s=p u^3,\quad M=w^3 .
\]

The second possibility forces \(d\gg p^2\). This stronger exclusion, which suffices for **all** pairs in our ranges, can be seen without minimizing. Use the same primary factorization as in [the descent at three](Dec26Image63Frequency.md) with \(\omega^2+\omega+1=0\). In the first case \(3\nmid d\). Reduction modulo nine excludes \(p\equiv4\bmod9\), and for \(p\equiv7\bmod9\) it forces \(a\equiv b\bmod3\). Then \(C=-b+(a-b)\omega\) is primary with norm \(M\). In the second case use \(C=a-3s+3s\omega\), also primary with norm \(M\). Each \(C\) is coprime to its conjugate by primitivity and \(3\nmid M\), so if \(M=w^3\) then \(C=(r+l\omega)^3\), \(w=r^2-rl+l^2\). In the first case its trace is \(-s=(2r-l)(r-2l)(r+l)\). In the second case the second coefficient gives \(s=rl(r-l)\). Since \(p\mid s\ne0\), some nonzero linear factor is divisible by \(p\). Consequently \(w\gg p^2\), as claimed. This precludes \(H\le X^{3/2}\) since \(H\gg X^{1/3}d\). It also precludes the denominator range in (2).

In the remaining possibility \(s=u^3,\ M=pw^3\). In the two cases we obtain, respectively,
\[
           c_1v^2+c_2u^6=4p w^3,\qquad
           (c_1,c_2)=(3,1)\text{ or }(1,27).                        \tag{4}
\]
In particular \(3\nmid w,\ (u,w)=1,\ \gcd(u,v)\le2\). The last assertion follows since a common divisor divides \(a+b\) and \(a-b\).

## Applying the counting estimate

Group \(w\) and \(u\) into dyadic intervals of lower endpoints \(W,U\). These parameters are polynomially bounded in each application. We have \(U\ll X^{1/6}W^{1/2}\), and \(|v|\ll\sqrt X\,W^{3/2}\). For fixed \(w\), the possible classes
\[
       v\equiv \rho u^3\bmod w^3,\qquad
       c_1\rho^2+c_2\equiv0\bmod w^3
\]
number \(O_\epsilon(X^\epsilon)\) by CRT and the elementary unit square-root count, including at the powers of two. For a given class choose an integer representative \(\rho\). Write \(v=\rho u^3-mw^3\). Then
\[
    |\alpha u^3-m|\le\lambda,\qquad
       \alpha=\rho/w^3,\qquad \lambda=C\sqrt X/W^{3/2}
\]
with \(C\) an absolute constant, and \(\gcd(u,m)=\gcd(u,v)\le2\). Apply (3) when \(\lambda\le1/4\), and use \(O(\lambda U)\) pairs directly when \(\lambda>1/4\). Each pair and \(w,\rho\) determine \(p\) by (4). This gives the bound
\[
          \ll_\epsilon X^\epsilon
              \left(W U^{3/4}+\frac{\sqrt X\, U}{W^{1/2}}\right)
          \ll_\epsilon X^\epsilon\left(W U^{3/4}+X^{2/3}\right)        \tag{5}
\]
on every block.

If \(H\le B\), then \(pw^3=M\ll B^2\), so \(W\ll(B^2/X)^{1/3}\). Consequently
\[
           W U^{3/4}\ll X^{1/8} W^{11/8}\ll X^{-1/3}B^{11/12}.
\]
Summing logarithmically many blocks proves (1), with the logarithms absorbed in \(X^\epsilon\). In particular the bound at \(B=X^{16/11-\epsilon}\) is \(O_\epsilon(X^{1-\epsilon/2})\) for \(0<\epsilon\le1/2\), using a smaller loss exponent in (1).

If \(d\le X^{1+\eta/8}\) and \(u\ge X^\eta\), then \(WU^{3/4}\ll X^{1-\eta/8}\). Thus (5) excludes such pairs outside \(O_\eta(X^{1-\eta/16})\) primes. The [direct denominator estimate, (3)](Dec26Image63LeastHeight.md) allows us to exclude also every pair with \(d<X^{1-\eta/8}\) at the same cost. On the remaining pairs we have
\[
          0<x+y\le 9u^3/d\le 9 X^{-1+25\eta/8}.
\]
Since \(p=(x+y)Q(x,y)\le3(x+y)\max(|x|,|y|)^2\), these inequalities prove (2) for sufficiently large \(X\).

## Hard residue classes for the integer coordinate

In the classes \(n\equiv\pm3\bmod9\), the [power-saving theorem](Dec26PowerSaving.md) uses signed prime slices \(n-z^3=\pm p\) with \(p\equiv7\bmod9,\ p\asymp X\). Keep its simultaneous denominator conditions and its integral local points. In addition, for any fixed \(0<\epsilon\le1/2\) and \(0<\eta\le1/5\), **every** rational pair on each retained slice has \(H>X^{16/11-\epsilon}\). For any such pair with \(d\le X^{1+\eta/8}\), one has \(|x+y|<X^{-1+4\eta}\) and \(\max(|x|,|y|)>X^{1-2\eta}\). The estimates above hold unchanged up to constant factors on the finitely many dyadic prime intervals involved. Alternatively apply the height estimate with \(\epsilon/2\) and the proof of (2) directly with \(d\le X^{1+\eta/8}\) and \(p\asymp X\).

Indeed each excluded prime can affect at most \(O(X^{1/3})\) pairs \((n,z)\) in the window \(2X^{1/3}\le |z|\le 3X^{1/3}\). The lower count per admissible level outside the original exceptional set is \(X^{1/3-o(1)}\). Hence only a power-saving number of levels can lose half that count. The rational existence assertion for the surviving slices uses the same [Dasgupta–Voight theorem](https://arxiv.org/pdf/1707.05874#page=1) as in the prime branch of the coordinate theorem. This argument concerns selected integer coordinates and does not imply that all coordinates on a given level have the obstruction.

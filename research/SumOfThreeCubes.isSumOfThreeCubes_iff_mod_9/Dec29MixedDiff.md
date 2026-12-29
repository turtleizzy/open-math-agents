# Mixed differences and the starting depth of balanced ternary rows

For each admissible signed integer \(n\) and each \(r\ge1\), there is
a balanced ternary row sustaining surplus \(r+1\) at all depths starting at
\[
                         J\le \frac{4r}{3}+O(\log^4(2+r)).
\]
The implied constant is absolute. This improves the square-root error in the
[earlier bound](Dec28XSBlocks.md). The five classes other than
\(\pm3\bmod9\) still have the stronger \(J\le r+29\).

Concretely, a row is a sequence \(T_i\in\mathbb Z^3\) with
\(2\|T_i\|_\infty<3^i\) and \(T_{i+1}-T_i\in3^i\{-1,0,1\}^3\).
Surplus \(r+1\) means that, for \(F(x,y,z)=x^3+y^3+z^3\),
\[
                 3^{i+r+1}\mid F(T_i)-n\quad(i\ge J).
\]
The [rigidity theorem](Dec28XSTernary.md) would yield an integer solution
if **one row** worked for every surplus with a starting depth depending
on the surplus. Here the row itself can change.

The finite criterion below and its application to infinite rows are Lean
theorems. The construction of lists by trigonometric polynomials and the
asymptotic deduction use an external theorem on paper.

## A finite criterion

Take a list \(L=(h_1,\ldots,h_d)\) of positive integers. Define
\[
 \begin{aligned}
 W&=\sum_i h_i,\qquad
 P_L(X)=\prod_i(X^{h_i}-1),\qquad M=\sum_k |[X^k]P_L|,\\
 C_d&=\prod_{i=0}^{d-1}(1-2i),\qquad
 D=d+v_3(C_d)+\sum_i v_3(h_i).
 \end{aligned}
\]
The [Lean criterion](Dec29MixedDiffCriterion.lean) states that if
\[
 j\ge2,\qquad 28\le D,\qquad D+1\le2j,\qquad
               108(M+1)(W+1)3^j\le3^D,                            \tag{1}
\]
then the exclusion of \(4,5\bmod9\) is equivalent to existence of a row
with surplus \(3j+1\) from depth \(3j+D+1\). In particular this uses
the size of the coefficients **after collecting like terms**.

## Exact valuation for arbitrary increments

Let \(A,B,c\) be units at three and fix an integer sequence \(t_i\equiv1\bmod3\)
satisfying \(At_i^2\equiv B+3ci\bmod3^{D+1}\). Write
\(\Delta_h t_i=t_{i+h}-t_i\). The [exact calculation](Dec29MixedDiffValue.lean)
is
\[
                   v_3(\Delta_{h_1}\cdots\Delta_{h_d}t_0)=D.      \tag{2}
\]
No lower bound on the individual orders \(v_3(h_i)\) is imposed.

Here is the reason for exactness. For a polynomial \(P\) write
\(P_j=j![X^j]P\). Suppose \(v_3(P_d)=a\) and higher \(P_j\) have
valuation at least \(a\). If \(d\ge1,\ v_3(h)=e\ge1\), replacing \(P\)
by \(P(X+h)-P(X)\) gives the same hypotheses with \(d-1,a+e\).
Indeed the new terms of index \(j\ge d-1\) are
\[
        hP_{j+1}+\sum_{i\ge2} h^i P_{j+i}/i!
                     \equiv hP_{j+1}\pmod{3^{a+e+1}}
\]
because \(v_3(i!)\le i-2\) for \(i\ge2\).
[Derivative calculation](Dec29MixedDiffJet.lean) ·
[Iteration](Dec29MixedDiffOrder.lean)

Use an [integral approximation](Dec29MixedDiffSquare.lean)
\(P(X)^2\equiv b^2(1-X)\bmod X^{D+2}\) of degree at most \(D+1\)
with \(b=P(0)\) a unit at three. Through this degree
\((-2)^j P_j=b C_j\). Choose \(x\) of valuation one with
\(Bx\equiv-3c\bmod3^{D+1}\). Then
\(bt_i\equiv t_0P(xi)\bmod3^{D+1}\), since the squares agree and the
sum is a unit. The iteration with steps \(xh_i\) now gives (2).
[Branch comparison](Dec29MixedDiffBranch.lean)

Put \(Q=3^{D+1}\) and use centered representatives
\(2|t_i|\le Q\). Some \(0\le i\le W\) satisfies
\[
                   Q-2|t_i|\ge 108\cdot3^j(W+1).                 \tag{3}
\]
Otherwise replace \(2t_i\) by its representative of absolute value
\(Q-2|t_i|\) obtained by subtracting or adding \(Q\).
The mixed difference of these representatives is a linear combination
with coefficients from \(P_L\), so (1) makes it strictly smaller than
\(3^D\) in absolute value, contradicting (2).
[Coefficient bound](Dec29MixedDiffOperator.lean) ·
[Centered roots](Dec29MixedDiffMargin.lean)

## Constructing the row

By negation the remaining case is \(n=3m,\ m\equiv1\bmod3\).
Take \(P=3^j\), \(c_0\in\{1,4,7\}\) with \(U=(2+c_0^3)/3\equiv m\bmod9\)
and \(g=(c_0^6-4)/3\). Two [scalar lifts](Dec29FiniteDiffBase.lean) give
\[
 m=Ur_0^3+6c_0Ur_0P^4v^2+2gP^6v^3+P^6 B,
 \qquad |r_0|\le3P^4,\quad |v|\le P^2
\]
with \(r_0,v\equiv1,\ B\equiv2\bmod3\).
Apply (3) with \(A=2r_0,\ c=-4c_0Ur_0v\). Set
\[
 V=v+P^2i,\quad a=r_0+c_0^2P^2V,\quad z=c_0r_0-2P^2V,\quad
                  T=(a+P^3t_i,a-P^3t_i,z).
\]
Because \(Q\mid P^2\), [expansion](Dec29FiniteDiffExchange.lean)
gives \(3P^6 Q\mid n-F(T)\). The [margin](Dec29FiniteDiffSize.lean)
gives \(2\|T\|_\infty<P^3 Q\). The first two entries differ by a
number of order exactly \(3j\), and their sum is a unit at three.
The [regular exchange](Dec28XSTriRegular.lean) extends this triple
to the required [infinite row](Dec29MixedDiffRow.lean).

## Using nonnegative trigonometric polynomials

By [Belov and Konyagin, Izvestiya 60 (1996), abstract and theorem on
the decreasing coefficients](https://doi.org/10.1070/IM1996v060n06ABEH000095),
for each \(d\ge3\) there are integers
\(a_1\ge a_2\ge\cdots\ge a_d\ge0\) with \(\sum a_k=d\) and
\(\sum a_k\cos(k\theta)\ge-K\) everywhere, where \(K=O(\log^3 d)\).
Use \(a_k\) copies of \(k\) in \(L\). Thus \(W\le d^2\).

First, \(a_1\le2K\) by integrating the nonnegative polynomial
\(K+\sum a_k\cos(k\theta)\) against \(\cos\theta\).
For any \(b\ge1\),
\[
            0\le d/b-\sum_{b\mid k}a_k\le a_1.
\]
Indeed write the decreasing list as a sum of \(a_1\) indicators of
initial intervals and round each interval length down after division by \(b\).
Summing with \(b=3^i,\ i\ge1\), and bounding the tail for \(3^i>d\)
by a geometric series, gives \(\sum v_3(h_i)=d/2+O(\log^4 d)\).
Also \(|C_d|=(2d-2)!/(2^{d-1}(d-1)!)\), so the factorial valuation
formula gives \(v_3(C_d)=d/2+O(\log d)\). Hence \(D=2d+O(\log^4 d)\).

Second, take \(\rho=1-1/d\). For \(|z|=1\) we have
\(\rho|1-z|^2\le |1-\rho z|^2\). The convergent power series of the
logarithm gives
\[
 \log |P_L(e^{i\theta})|
 \le -\tfrac d2\log\rho
       -\sum_{m\ge1}\frac{\rho^m}{m}\sum_{k=1}^d a_k\cos(mk\theta)
 \le O(1)+K\log d.
\]
At zeros the corresponding product bound is automatic. Each coefficient
is bounded by the maximum on the unit circle by Fourier inversion, so
\(\log(M+1)=O(\log^4 d)\). This is the product estimate used in the
[Erdős–Szekeres problem](https://lubinsky.math.gatech.edu/SelectedPapers_files/ErdosSzekeresSurveyPaperMay2023.pdf#page=6).

Finally take \(j=\lceil r/3\rceil\) and
\(d=\lceil j/2+C\log^4(2+j)\rceil\) for a sufficiently large absolute
constant \(C\). For all sufficiently large \(j\), (1) holds and
\(3j+D+1=4j+O(\log^4(2+j))\). Weaken the surplus to \(r+1\).
The finitely many smaller \(r\) are covered uniformly by the
[earlier fixed-surplus construction](Dec28XSTriUniform.lean).

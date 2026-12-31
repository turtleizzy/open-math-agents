# Four adaptive batches at the full omission exponent

This paper reduction strengthens [Game](Dec31FRGame.md).
It uses [Window](Dec31FRWindow.md), including its dynamical
input, with a sparser set of small primes. The elementary
index argument of [Index](Dec31FRIndex.md) lets that set have
bounded total log size relative to \(\log X\).

Fix any signed integer \(n\) and parameters
\[
                       0\le\alpha,\sigma<1/3 .
\]
Use moduli \(X^\sigma\le q\le X\). In addition to
[the rules of Game](Dec31FRGame.md), allow up to
\(\lfloor X^\alpha\rfloor\) distinct omissions over the whole
play. Repeated requests receive the same answer or omission.
The other answers must satisfy the hit, gain and divisibility
conditions throughout the play.

**Theorem.** The following are equivalent.

1. The integer \(n\) is a sum of three signed integer cubes.
2. There is a fixed \(\eta>0\) such that, for each fixed positive
   integer \(k\), at arbitrarily large cutoffs the answerer has a
   winning strategy for four batches with a total of at most
   \(kX^\alpha\) queries.
3. The same as 2 with the gain implication replaced by
   \(\|Z_q\|_\infty\le Cq^{4/3}\) for some fixed \(C\).

One sufficiently large \(k=k(n,\alpha,\sigma)\) works.
This closes the query exponent for adaptive play in the sense
that \(\lfloor X^\alpha\rfloor\) queries can all be omitted,
whereas a constant multiple suffices for the equivalence.
There is no power or logarithmic loss. For \(\alpha<\sigma\)
and admissible \(n\), [Sparse, item 3](Dec31FRSparse.md)
answers every *single* batch of size at most
\(X^{\alpha+2\sigma/9-\delta}\), with any fixed \(\delta>0\),
for all large \(X\). Whether the answerer can meet these four
adaptive batches at every admissible level remains open.

## A copy with a prescribed set of band primes

Choose parameters
\[
 \begin{gathered}
  \max(\alpha,\sigma)<\rho<\rho'<\beta'<\beta<1/3,\qquad
        \beta/2<\theta<1/3,\\
  a>1,\qquad \rho(1-1/a)>\alpha,\qquad
  T=\log X,\quad Y=\lfloor T^a\rfloor .
 \end{gathered}
\]
Assume \(n\) is unrepresented, so in particular \(n\ne0\).
Let \(\mathcal S\) be **any** set of
\(b=\lceil A T/\log Y\rceil\) primes from \([Y/2,Y]\) away
from \(3n\), for a sufficiently large fixed \(A=A(n)\).
In a single copy all answers will be required to be present.

Use Window with the following substitutions.

* Replace \(\mathcal B\) by \(\mathcal S\), and take
  \(K=10^8(a+1)\log T\).
* The small primes at which the systems must agree through
  \(M_\ell=\ell^{\lfloor3004\log Y/\log\ell\rfloor}\) are
  \[
              \mathcal D=\mathcal S\ \cup\
                       \{\ell:\ell\le2K^{1+1/40},\ \ell\text{ prime}\}.
  \]
  Use \(L=\prod_{\ell\in\mathcal D} M_\ell\), which still satisfies
  \(\log L=O_{A,a}(T)\). All primes of \(3n\) belong to the second
  set eventually.
* In (3) of Window require the charge congruences only at
  \(\ell\in\mathcal S\).

The conclusion of Window is unchanged with these choices.
Indeed the required independent bits and small uniform exponents
remain available, and the auxiliary prime exceeds \(Y\).
The same \(o(\sqrt T)\) log cost and tail start apply, with
\(e^{-K/1000}<Y^{-10000}\). In applying
[Cross](Dec30SCritCross.md), restrict all multipliers to primes
of \(\mathcal D\). Its isolated comparison and rectangular
grids need \(h\) only in \(\{1\}\cup\mathcal S\), and the
other factors there are powers of two and three. Restrict the
linear functional argument to \(t\le Y^6\) supported on
\(\mathcal D\). Its reference remains available, and the final
step uses the powers \(B\) only for primes in \(\mathcal S\)
and the same restricted indices \(h\). This proves the charge
congruences needed here.

The union in the center argument still has relative size
\(1/3-o(1)\) or greater in \(\mathcal S\), so its log size is
at least \((1/3-o(1))AT\). The product comparison with fixed
powers of \(X\) is unchanged. The deterministic step of Index
works with \(Y=T^{a}+O(1)\). It only uses that the primes
are in \([Y/2,Y]\), that \(\log Y=o(T)\), and that the
available total log size exceeds \(C_1T\). In each step the
forbidden product is still polynomially bounded in \(X\)
independently of \(\mathcal S\). All other arguments in
Window carry over. In particular its contradiction works along
any sequence of such sets \(\mathcal S\).

## Forcing many factors of each query into the set

Fix
\[
              j=\lceil\rho T/\log Y\rceil,\qquad
              0<\delta<\min(\rho'-\rho,\ (\beta'-\rho)/4).
\]
We construct the four batches so that **every queried modulus**
has at least \(j\) distinct prime factors in \(\mathcal S\).
Choose any product \(G_0\) of \(j\) distinct members, of size
\(X^{\rho+o(1)}\). Use the following version of Game.

* Group the \(M_\ell\) for \(\ell\in\mathcal D\) greedily
  in blocks of product \(D_i\le X^\delta\). There are boundedly
  many blocks. The first references are \(G_0D_i\).
* In the second batch for a chosen \(p\le X^\theta\) use
  \(G_0Q_p\) and the least common multiples with the first
  references. These are at most
  \(X^{\rho+\delta+1-\beta'+o(1)}<X\), since \(G_0\) is common.
* For the auxiliary prime \(h\), use \(G_0h\) in the third
  batch. Its size is \(X^{\rho+o(1)}\).
* In the last batch ask for any \(q\) in (1) of Window in the
  modified system, with the chosen \(p\) and optional \(h\).
  Include the following bridges in the same batch.

For a reference \(G_0D\), where \(D=D_i,Q_p\) or \(h\),
put \(g=\gcd(q,D)\). Choose \(G_1\) of \(j\) distinct primes
of the product \(G\) in the requested \(q\) so that \(gG_1\mid q\).
This is possible. The prime of \(Q_p\) and the auxiliary prime are
absent from \(G\) by construction. For \(D_i\), discarding all
factors of \(G\) dividing \(D_i\) leaves a product
\(>X^{\beta-\delta}\), and \(\beta-\delta>\rho\).

Join the sets of primes of \(G_0,G_1\) by swapping out and in
equal-sized portions of their set differences, at most
\(\lfloor\delta T/\log Y\rfloor\) primes in each portion.
This takes \(O_{\rho,\delta}(1)\) steps. Query \(g\) times
each intermediate product, including the endpoints, and \(g\)
times the squarefree product of the union at each step.
All such moduli are at most \(X^{1-\beta'+\rho+\delta+o(1)}<X\)
and at least \(X^{\rho-o(1)}>X^\sigma\). They all contain
\(j\) members of \(\mathcal S\). The union moduli force agreement
modulo \(g\) all along the path, whose endpoints divide the
reference and \(q\) respectively. The argument is valid even
if \(g\) is not coprime to an intermediate product.

As in Game a winning answering strategy without any omissions
would now supply all the systems of the modified Window.
In particular, if \(n\) is unrepresented, at every sufficiently
large cutoff the reader has a winning questioning strategy on
**each** such \(\mathcal S\) for a copy with no omissions.
Otherwise take a sequence of successful copies and apply Window
as just modified. The deduction of a reader strategy uses only
backward induction in the finite game as described in Game.
The number of queries per copy is bounded independently of
\(\mathcal S,X\) and the answers.

## Packing the copies

Let \(\mu=\rho(1-1/a)>\alpha\). Choose an integer \(J\)
with \(J(\mu-\alpha)>1\), and take
\(N=\lceil2J X^\alpha\rceil\) independent uniform choices of
\(\mathcal S\) as above. Each is possible eventually since
the full band has \(\gg Y/\log Y\) primes.

For any fixed \(q\le X\), it has at most \(T/\log(Y/2)\)
distinct prime factors in the band. The probability of
having at least \(j\) in a given copy is at most
\[
       \binom{\lfloor T/\log(Y/2)\rfloor}{j}
              \left(\frac{b}{\#\mathcal B}\right)^j
                           \le X^{-\mu+o(1)},
\]
where \(\mathcal B\) is now the full band. Use sampling without
replacement and the union bound over subsets. The binomial
coefficient is \(X^{o(1)}\), and \(b/\#\mathcal B\ll T/Y\).
Thus the probability that any modulus through \(X\) is eligible
in \(J\) or more copies is at most
\[
             X N^J X^{-J\mu+o(1)}=o(1).
\]
Fix a choice with no such collision. This packing works for
every subsequent choice of moduli in the copies, including
all the adaptive choices of the bridges.

Run the questioning strategies in parallel by batches. Abandon
each copy on its first omission. Since any modulus occurs in
fewer than \(J\) copies, at most \(J X^\alpha\) copies can be
lost. At least one copy has no omissions, contradicting a winning
answering strategy. The total query count is \(O(X^\alpha)\).
The converse and the implications between the height and gain
versions follow as in Game. This proves the theorem.

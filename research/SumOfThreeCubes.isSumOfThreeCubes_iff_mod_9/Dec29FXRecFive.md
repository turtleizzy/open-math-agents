# Five-adic control at the sharp additive defect

Use
\[
 Y^3-n=d\,Q(X,Z),\qquad Q(X,Z)=X^2-XZ+Z^2,\qquad
                 \Delta=X+Z-d.
\]
Let \(n\) be any noncube integer prime to five. Write
\(\lambda=(3+\sqrt5)/2,\ \gamma=(\lambda-1)/\sqrt5\) and
\(\theta=\sqrt5-2\).

**Theorem.** For each integer \(b\) and each \(h\ge1\) one can impose
\[
                            \Delta\equiv 3b \pmod{5^h}               \tag{1}
\]
on a sequence attaining the sharp constant of
[the small-coordinate bound](Dec29FXReciprocal.md), subject only to
the following sufficient condition on \(b\). If \(3\mid n\) and
\(n^2\equiv-1\bmod25\), assume
\(-bn\not\equiv 12,17,22\bmod25\).
In all other cases there is no restriction on \(b\).
In particular one can always take \(b=0\). More precisely,
\[
   |Y|\longrightarrow\infty,\qquad
   |Z|=|Y|^{(\sqrt5-1)/2+o(1)},\qquad
   |\Delta|/|Y|^\theta\longrightarrow
                  3(3/|n|^{2\gamma})^\theta .
\]
One can instead specify the allowed digits of one fixed
\(b\in\mathbb Z_5\) to increasing precision along a single sequence.

This adds prescribed congruences to the
[one-flex construction](Dec29ICN.md). It gives neither the value
zero for the defect nor a bound on the height in terms of the
modulus strong enough to force it. In particular the assertion
also holds at the forbidden residues modulo nine.

## Terminal pairs

Put \(N=-n\). Let \(F_i\) be the Fibonacci numbers with
\(F_0=0,F_1=1\), and write
\[
 e_0=e_1=1,\qquad e_{i+1}=3 e_i-e_{i-1},\qquad
 e_i=F_{2i-1}\quad(i\ge1).
\]
The formula follows from the Fibonacci recurrence.
In the integral exchange of [Reciprocal](Dec29FXReciprocal.md)
we have \(c_i=-N^{e_i}\) and \(r_i=N^{e_i-e_{i-1}}\). The states are
\[
       r_i x_{i-1}^3+x_i^3+N^{e_i}=L_i x_{i-1}x_i,
       \qquad x_{i-1} x_{i+1}=x_i^3+N^{e_i}.                       \tag{2}
\]
At a large index \(k\) we use the more general terminal condition
\[
        x_{k-1}=D,\quad x_k=\epsilon,\quad
        D\mid N^{e_k}+\epsilon,\qquad \epsilon\in\{1,-1\}.          \tag{3}
\]
It reverses to an integral solution at index one. Indeed \(D\)
is prime to \(N\), and (3) supplies the two divisibilities and
coprimality in the backwards proof in Reciprocal.

For a fixed nonzero \(D\) and sign, letting \(k\to\infty\) through
the allowed indices preserves the asymptotic constant. In fact
\(|x_{k-2}|=|N|^{e_{k-1}}+O_D(1)\). All earlier absolute values
grow strictly going backwards for large \(k\), by the same
estimate as for sign pairs. With \(M=|N|^{e_{k-1}}\) the logarithmic
errors \(\log|1+N^{e_i}/x_i^3|\) for \(i<k-1\) are \(O_D(M^{-2})\).
Consequently
\[
  \log|x_0|-\lambda\log|x_1|
       =\lambda^{2-k}(\log M-\lambda\log|D|+O_D(1/M))+O_D(M^{-2})
       \longrightarrow\gamma\log |n|.
\]
It remains to arrange \(3\mid L_1\) and \(x_1\equiv b\bmod5^h\)
with \(D\) fixed as \(k\) grows. Then \(a=x_1,\ u=x_0,\ Y=-L_1/3\)
give \(X=Y+a,\ Z=a-u,\ d=Y-a-u,\ \Delta=3a\) as before. A diagonal
choice, one sufficiently large index for each increasing precision,
gives the assertion about a single sequence.

## Two elementary isometries

For odd positive \(i,j\) congruent modulo four, we have
\[
                     v_5(F_i-F_j)=v_5(i-j).                        \tag{4}
\]
Indeed for \(i>j\) set \(u=(i+j)/2,\ v=(i-j)/2\).
The difference is \(L_u^{\rm Fib} F_v\) by the ordinary Binet
identities, where \(L_u^{\rm Fib}\) denotes the Lucas number and
\(v\) is even. The Lucas sequence modulo five repeats \(2,1,3,4\).
Also \(v_5(F_v)=v_5(v)\). For the latter identity the Fibonacci
sequence modulo five has period 20 and zeros exactly at multiples
of five. For \(m\ge1\), writing the two Binet roots as \(\alpha,\beta\),
expansion of \((\alpha^m)^5-(\beta^m)^5\) gives
\[
    16 F_{5m}
     =5 F_m\big((L_m^{\rm Fib})^4+10(L_m^{\rm Fib})^2 F_m^2
                                      +5 F_m^4\big).
\]
This proves the valuation by induction. The periods of the Fibonacci
sequence modulo three and four divide 8 and 6 respectively, checked
by recurrence. For \(v\mid u\), \(F_v\mid F_u\) by the addition
formula.

We will also use
\[
   v_5(A^j-1)=v_5(A-1)+v_5(j)
               \quad (A\equiv1\bmod5,\ j>0),                      \tag{5}
\]
with infinite valuation allowed. For \(5\nmid j\) use the geometric
sum. The remaining step follows by expanding a fifth power.
The same argument applies to five-adic units.

First choose the unique sign \(\epsilon\equiv-N^2\bmod5\).
For \(i\equiv3\bmod24\) put
\[
                 R_i=\frac{N^{F_i}+\epsilon}{N^2+\epsilon}.
\]
Here \(F_i\equiv2\bmod4\), so \(R_i\) is an integer and
\[
                R_i\equiv1\bmod3,\qquad
         v_5(R_i-R_j)=v_5(i-j),\quad v_5(R_i)=v_5(i).               \tag{6}
\]
For the congruence at three use \(F_i/2\equiv1\bmod3\) if the
denominator vanishes modulo three, and the ordinary quotient otherwise.
For the isometry use (4) and (5) with \(A=-\epsilon N^2\).
The same computation on \(A^{F_i/2}-1\) gives the last assertion.
Thus \(R_i\bmod5^h\) ranges over all units when \(5\nmid i\).
Indeed (6) gives an injection on residue classes of \(i\) and hence
a bijection. The index can also be taken prime to 13 by CRT.

Second, when \(N^2\equiv-1\bmod5\), put
\[
             c=v_5(N^2+1).
\]
Use either sign \(\epsilon\). Now for \(i\equiv1\bmod24\) define
\[
                      S_i=\frac{N^{F_i}+\epsilon}{N+\epsilon}.
\]
Here \(F_i\equiv1\bmod4\), \(N+\epsilon\) is a unit at five,
and \(v_5(N^4-1)=c\). Hence
\[
        S_i\equiv1\bmod5^c,\qquad
                     v_5(S_i-S_j)=c+v_5(i-j).                      \tag{7}
\]
This time **ratios** \(S_i/S_j\) suffice. They attain every residue
\(1\bmod5^c\) to precision \(5^h\) with
\[
             j\mid i,\qquad i,j\equiv1\bmod24,\qquad (i,65)=1.     \tag{8}
\]
For \(h\le c\) take both indices equal to one. For \(h>c\), (7)
gives a bijection from residues of the index modulo \(5^{h-c}\)
to the required units. Disallowing multiples of five removes one
fifth. This remaining set and any translate by multiplication in
the group must meet, so the ratios cover it. Choose \(j\) realizing
the denominator and prime to \(24\cdot65\), then choose \(i\)
realizing the numerator, divisible by \(j\) and prime to 13.
These choices are compatible by CRT. Since \(F_j\mid F_i\) with
odd quotient, the ratio is an integer.

## A short orbit at five

Let \(B\in\mathbb Z_5^\times\) be the unique cube root of \(N\),
which exists since cubing permutes the units modulo five and the
derivative is a unit there. Set
\[
        t_i=x_i/B^{e_i},\qquad l_i=L_i B^{e_{i-1}-2 e_i}.
\]
Equation (2) becomes \(t_{i-1}^3+t_i^3+1=l_i t_{i-1}t_i\).
Reading the states **backwards**, \((t_i,t_{i-1},l_i)\)
evolves by the polynomial map
\[
 \Phi(x,y,l)=(y,z,lz-xy^2),\qquad z=ly-x^2.
\]
This is just the normalized exchange in reversed order. For units
\(x,y\), write
\[
 P(x,y)=\left(x,y,\frac{x^3+y^3+1}{xy}\right),
 \qquad G_k(x,y)=\big(\Phi^{k-1}P(x,y)\big)_1,                     \tag{9}
\]
where the subscript means the first coordinate. For (3),
\(t_1=G_k(\epsilon/B^{e_k},D/B^{e_{k-1}})\).

All the finite checks for the orbit below consist of evaluating
\(\Phi\), its derivative, or its values at two nearby arguments.
The state \(P(2,1)\) modulo five has period 13. In order, the states
are
\[
\begin{array}{rrrr}
 (2,1,0)&(1,1,3)&(1,2,0)&(2,4,1)\\
 (4,0,3)&(0,4,2)&(4,3,1)&(3,2,1)\\
 (2,3,1)&(3,4,1)&(4,0,2)&(0,4,3)\\
 (4,2,1).
\end{array}
\]
At the initial state, in coordinates \(x,y\) with \(l\) as in \(P\),
the derivative of the return \(\Phi^{13}\) on the surface is
\(\left(\begin{smallmatrix}1&0\\4&1\end{smallmatrix}\right)\)
modulo five. Indeed the derivative in three coordinates is
\(\left(\begin{smallmatrix}2&4&4\\4&1&0\\3&3&4\end{smallmatrix}\right)\)
and the tangent vectors in the two coordinates are
\((1,0,1),(0,1,4)\). Hence \(\Phi^{65}\) has identity derivative
on the tangent space there and at \(P(-1,2)\bmod5\), the last state.
The latter follows by transporting tangent vectors along the orbit,
since the inverse map on the surface is obtained by swapping the
first two coordinates before and after \(\Phi\). Every state above
either residue returns modulo \(5^h\) under \(\Phi^{13\cdot 5^h}\).
For this last assertion, starting with a return modulo \(5^r\)
with identity derivative modulo five, five iterations give a return
modulo \(5^{r+1}\), by Taylor expansion to first order. One may
use the two coordinates \(x,y\) for this calculation of the return
map, which is analytic with integral Taylor coefficients there.

Here are the two small derivative tables. Each entry is
\((G_j,\partial_y G_j)\bmod5\). For \(P(-1,2)\) the indices can
be changed by multiples of 65. For \(P(2,1)\) they can be changed
by multiples of 13, since the \(y\)-tangent vector is already fixed.
\[
\begin{array}{c|rrrrr}
 (x,y)=(-1,2),\ j&7&3&5&9&19\\ \hline
       &(0,4)&(1,3)&(2,1)&(3,3)&(4,2)
\end{array}
\qquad
\begin{array}{c|rrrr}
 (x,y)=(2,1),\ j&6&2&8&5\\ \hline
       &(0,1)&(1,1)&(3,1)&(4,4)
\end{array}                                                        \tag{10}
\]
Thus every listed residue has a unit derivative at the indicated
index.

A displacement on the second orbit is also needed. Take
\(i_5^2=-1,\ i_5\equiv2\bmod5\) in \(\mathbb Z_5\), so
\(i_5\equiv7\bmod25\). Put \(P_*=P(i_5,1)\), \(v=(0,4,1)\).
Then for \(j\ge0\)
\[
      \Phi^{13\cdot5^j}(P_*)\equiv P_*+5^{j+1}v\bmod5^{j+2}.      \tag{11}
\]
For \(j=0\) the calculation starts at \(P(7,1)\equiv(7,1,10)\)
modulo 25 and gives \((7,21,15)\). For \(j=1\), use
\(P(7,1)\equiv(7,1,85)\) modulo 125. The output is \((7,101,110)\).
Since \(P_*\equiv P(7,1)\bmod25\) and \(\Phi^{65}\) has identity
derivative on the surface modulo five there, the change of input
does not affect the displacement modulo 125.

For the induction at \(j\ge1\) work in the coordinates \(x,y\)
and take \(g=\Phi^{13\cdot5^j}\) in these coordinates. Let \(z\)
be the coordinate pair of \(P_*\), \(A=g'(z)\), \(r=j+1\) and
\(\delta=g(z)-z\in 5^r\mathbb Z_5^2\).
Taylor expansion gives
\[
 g^5(z)-z\equiv (I+A+A^2+A^3+A^4)\delta\bmod5^{2r}.
\]
Since \(A\equiv I\bmod5\), the matrix in parentheses is \(5I\bmod25\).
As \(2r\ge r+2\), this gives the induction step. To read the
third coordinate use \(P\) and the tangent vector \(v=4(0,1,4)\bmod5\).

For each \(j\) in the second table and \(r\ge1\), there are indices
\(k\equiv j\bmod13\) with \(G_k(i_5,1)\) equal to any prescribed lift
of \(G_j(2,1)\bmod5\) modulo \(5^r\). Indeed increasing \(k\) by
\(13\cdot5^a\) changes its value modulo \(5^{a+2}\) by
\[
                5^{a+1}\,4\,\partial_y G_j(2,1),                    \tag{12}
\]
by (11) and (10). This gives each new digit uniquely while all
preceding digits are unchanged. We may then also require
\(k\equiv0\bmod3\) by the return modulo \(5^r\) and CRT.

A third starting residue allows the previously missing digit \(2\).
Write \(P_\dagger=P(-i_5,i_5)=(-i_5,i_5,1)\). This reduces to
\((3,2,1)\), another point in the orbit of \(P(2,1)\). For
\(a=0,1,2,3,4\) in order the values of
\[
        (G_{2+13a}(-i_5,i_5),G_{7+13a}(-i_5,i_5))\bmod125
\]
are
\[
     (57,27),\ (7,2),\ (82,102),\ (32,77),\ (107,52),
\]
by starting at \((68,57,1)\). In each case the \(y\)-derivatives
modulo five are \((1,3)\), computed with tangent \((0,1,4)\).
To continue these lifts use, for \(j\ge1\),
\[
     \Phi^{13\cdot5^j}(P_\dagger)
        \equiv P_\dagger+5^{j+2}(0,3,2)\bmod5^{j+3}.              \tag{14}
\]
Indeed \(i_5\equiv182\bmod625\) and 65 steps send \((443,182,1)\)
to \((443,557,251)\bmod625\). The induction for (11) applies
with \(r=j+2\), using \((0,3,2)=3(0,1,4)\bmod5\).
For a digit in place \(5^{j+2}\) with \(j\ge1\) we may thus adjust
\(k\) by multiples of \(13\cdot5^j\), since the derivative depends
only on \(k\bmod65\) for this starting residue. This gives \(k\)
with unit \(y\)-derivative and \(G_k(-i_5,i_5)\equiv w\bmod5^r\)
for every \(r\ge1\) if \(w\equiv2,7\bmod25\), and also for \(r=1\)
if \(w\equiv2\bmod5\). We can impose \(k\equiv1\bmod3\)
by the same return and CRT.

## Aligning the terminal data

Specify all choices at the fixed precision \(5^h\), with \(w=b/B\).
Changing \(k\) by a multiple of \(24\cdot13\cdot 5^h\) preserves
\(e_k,e_{k-1}\bmod4\cdot5^h\) by (4) and the period modulo four.
Thus \(B^{e_k},B^{e_{k-1}}\bmod5^h\) are unchanged, by (5) on \(B^4\).
The values in (9) above the chosen residue pairs are unchanged
modulo \(5^h\) as well.

### Either \(3\nmid N\) or \(N^2\equiv1\bmod5\)

Take \(\epsilon\equiv-N^2\bmod5\) as in (6). Require
\[
       k\equiv
       \begin{cases}5\bmod24,&\epsilon=-1,\\17\bmod24,&\epsilon=1.
       \end{cases}                                                \tag{13}
\]
Then \(k\equiv2\bmod3\), so \(e_k\equiv2\bmod4\) and
\(\epsilon/B^{e_k}\equiv-1\bmod5\). Also choose \(k\) to be
congruent modulo 65 to the index of \(w\bmod5\) in the first
table of (10). These choices are compatible. There is a
\(y\in 2+5\mathbb Z_5\) with \(G_k(\epsilon/B^{e_k},y)=w\) by
simple lifting using the derivative in (10).

If \(3\nmid N\), choose a sign \(\sigma\equiv\epsilon N\bmod3\),
otherwise take \(\sigma=1\). Use (6) to choose \(i\equiv3\bmod24\),
prime to 65, with
\[
                 D=\sigma R_i\equiv B^{e_{k-1}}y\bmod5^h .
\]
Keeping \(k\) in its class modulo \(24\cdot13\cdot5^h\), require
\(i\mid 2k-1\). This is possible because the gcd of \(i\) with
the given modulus is three and \(2k-1\equiv0\bmod3\).
Now \(F_i\mid e_k\), both are \(2\bmod4\), and the quotient is
odd. Thus (3) holds at arbitrarily large indices, and the constructed
initial value \(x_1\) is \(b\bmod5^h\).

At three, first suppose \(3\nmid N\). The reference initial row
\(x_0=x_1=N,\ L_1=0\) satisfies (2) modulo three. Its state repeats
after 24 steps. At \(k=5\) the pair \((x_4,x_5)\) is \((-N,-1)\)
and at \(k=17\) the pair \((x_{16},x_{17})\) is \((N,1)\), by
iterating the exchange in Reciprocal. Since \(R_i\equiv1\bmod3\),
the two unit entries of our terminal pair agree with this reference
and force the same \(L_k\). Invertibility of the state transition
modulo three gives \(3\mid L_1\). If \(3\mid N\) all entries \(x_i\)
are units and the pairs repeat after three steps, with
\(x_{i+1}\equiv x_i x_{i-1}\bmod3\). In this case \(\epsilon=-1\),
so \(x_2\equiv-1\), forcing \(x_0+x_1\equiv0\bmod3\) and
\(3\mid L_1\).

### Both \(3\mid N\) and \(N^2\equiv-1\bmod5\)

First suppose \(w\not\equiv2\bmod5\). Choose
\(\epsilon N\equiv2\bmod5\). Use (12) with \(r=c\)
to find \(k\equiv0\bmod3\)
with \(G_k(i_5,1)\equiv w\bmod5^c\).
Since \(e_k\equiv1,\ e_{k-1}\equiv2\bmod4\) and
\(N\equiv\epsilon i_5\bmod5^c\), we have
\[
            \epsilon/B^{e_k}\equiv i_5,\qquad
                    B^{e_{k-1}}\equiv-1\bmod5^c.
\]
Now (10) gives a lift \(y\equiv1\bmod5^c\) with
\(G_k(\epsilon/B^{e_k},y)=w\). Apply (7) and (8) to choose
\[
                    D=-S_i/S_j\equiv B^{e_{k-1}}y\bmod5^h .
\]
Require \(i\mid 2k-1\) as before, now with gcd one. Both \(F_i\)
and \(e_k\) are odd, with \(F_i\mid e_k\). Hence (3) and the
prescribed residue of \(x_1\) hold at arbitrarily large indices.
Since \(3\mid N\), the quotient defining \(D\) gives
\(x_{k-1}\equiv-1\bmod3\). Again \(x_2\equiv-1\bmod3\) and
\(3\mid L_1\).

Finally, for \(w\equiv2\bmod5\) take \(\epsilon N\equiv-2\bmod5\),
so \(\epsilon N\equiv-i_5\bmod5^c\). As \(B^{-1}\equiv N\bmod5^c\),
we have \(w\equiv-bn\bmod5^c\). Thus either \(c=1\) or
\(w\equiv2,7\bmod25\). Choose \(k\equiv1\bmod3\) by (14) and
the preceding finite table, with \(G_k(-i_5,i_5)\equiv w\bmod5^c\).
Here both \(e_k,e_{k-1}\equiv1\bmod4\), and
\[
    \epsilon/B^{e_k}\equiv-i_5,\qquad
          -\epsilon/B^{e_{k-1}}\equiv i_5\bmod5^c.
\]
Lift the second argument to \(y\equiv i_5\bmod5^c\) as before.
Use \(D=-\epsilon S_i/S_j\equiv B^{e_{k-1}}y\bmod5^h\) and
\(i\mid 2k-1\). The same divisibility and lifting arguments work.
Now \(D\equiv-\epsilon\bmod3\), so \(x_0+x_1\equiv0\bmod3\)
by the period three. This completes the proof.

## Verification scope

[FiveFiber](Dec29FXFiveFiber.lean) checks the integral terminal
construction, the normalized surface equation, and invertibility of
the normalized polynomial map on that surface.
[FiveOrbit](Dec29FXFiveOrbit.lean),
[FiveTables](Dec29FXFiveTables.lean), and
[FiveExtra](Dec29FXFiveExtra.lean) check the linearization over
square-zero increments, the return at 13, its three derivative
columns, the two basic displacements for (11), the derivative
tables (10), the return of their tangent vectors, the finite
modulo-three table, the modulo-125 values and slopes for
\(P_\dagger\), and the base displacement for (14). The finite
evaluations use kernel reduction. These modules replayed in
that order with one Lean worker and the printed axiom lists
were subsets of `propext`, `Classical.choice`, and `Quot.sound`.
The asymptotic argument with general \(D\), the number-theoretic
isometries, the higher-power inductions and the CRT assembly are
paper proofs. No Lean theorem here asserts full (1).

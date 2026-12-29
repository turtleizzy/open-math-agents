# Composition with a cubic order and a unit orbit above 3

Let \(F(x,y,z)=x^3+y^3+z^3\). For
\[
 W=\begin{pmatrix}3&-4&-1\\-2&2&1\\-3&3&1\end{pmatrix},
 \qquad X_j=W^j(1,1,1)^{\mathsf t},\qquad n_j=F(X_j)
\]
there is an exact spacing law
\[
 3^{k+2}\mid n_{i+r}-n_i\quad\Longleftrightarrow\quad 3^k\mid r
       \qquad(i,r,k\ge 0).
\]
For each \(n\equiv3\bmod9\) and \(k\ge0\), there is exactly one
\(0\le j<3^k\) with \(n_j\equiv n\bmod3^{k+2}\).
Negation deals with \(n\equiv6\bmod9\). Each \(n_j\) is an exact integer
level represented by a primitive triple, and the spacing law makes all these
levels distinct. The first few triples and levels are

| \(j\) | \(X_j\) | \(n_j\) |
|---|---|---|
| 0 | (1,1,1) | 3 |
| 1 | (−2,1,1) | −6 |
| 2 | (−11,7,10) | 12 |
| 3 | (−71,46,64) | 1569 |
| 4 | (−461,298,415) | −35214 |
| 5 | (−2990,1933,2692) | 292125 |

This is a local result for a fixed integral recurrence. Matching an arbitrary
integer \(n\) exactly requires further work. In particular the exponents
selected by increasing \(k\) need not stabilize.

## The pairing

Write \(v=(a,b,c)^{\mathsf t}\), \(X=(x,y,z)^{\mathsf t}\),
\(p=(p_1,p_2,p_3)^{\mathsf t}\), \(h=x+y+z\), and
\[
 f(v)=a^2b-3b^2c-3c^2a-6abc .
\]
Consider the three matrices
\[
 M(X)=\begin{pmatrix}0&x+y&h\\x+z&h&0\\h&0&-3(y+z)\end{pmatrix},
 \quad
 N(v)=\begin{pmatrix}b+c&b+c&c\\a+b&b&a+b\\a&a-3c&a-3c\end{pmatrix},
\]
\[
 P(p)=\begin{pmatrix}
 p_2+p_3&p_1+p_2&p_1\\
 p_3&p_1+p_2&p_1-3p_3\\
 p_2+p_3&p_2&p_1-3p_3
 \end{pmatrix}.
\]
Their determinants are \(-F(X),-f(v),f(p)\), respectively. Multiplication
gives \(M(X)v=N(v)X\), \(N(v)^{\mathsf t}p=P(p)v\),
\(P(p)^{\mathsf t}X=M(X)^{\mathsf t}p\). The first matrix comes by
unimodular changes of bases from another presentation
\[
 M(X)=R^{\mathsf t}(zI+xA_0+yB_0)L_0,
\quad
 A_0=\begin{pmatrix}1&0&0\\0&0&-1\\0&1&-1\end{pmatrix},
 \qquad B_0=\begin{pmatrix}0&2&-1\\-1&-1&1\\-1&0&1\end{pmatrix},
\]
\[
 L_0=\begin{pmatrix}1&1&0\\0&1&1\\0&1&2\end{pmatrix},\qquad
 R=\begin{pmatrix}0&1&1\\-1&0&1\\1&0&-2\end{pmatrix}.
\]

## Exact transfer

Use \(\#\) for the adjugate. For arbitrary integral \(p,q,v\) put
\[
 \begin{split}
 t&=p\times q,\qquad H=H_{p,q}(v)=P(p)v\times P(q)v,\\
 T&=P(p)^\# P(q),\qquad L=P(q)P(p)^\#,\\
 G&=G_{p,q}(v)=(Tv)\cdot(P(q)^{\mathsf t}H),\\
 C_T(v)&=[v,Tv,T^2v],\qquad J_T(v)=\det C_T(v).
 \end{split}
\]
Then
\[
 \begin{split}
 H&=N(v)^\#t,\qquad M(H)v=-f(v)t,\qquad M(H)^\#t=-Gv,\\
 F(H)&=-f(v)G,\qquad f(p)G=J_T(v),\\
 H_{p,q}(Tv)&=(L^\#)^{\mathsf t}H_{p,q}(v).
 \end{split}                                                    \tag{1}
\]
These identities include singular inputs. Indeed,
\(A^{\mathsf t}u\times A^{\mathsf t}v=A^\#(u\times v)\) and
\(A^{\mathsf t}(Au\times v)=u\times A^\#v\) by cofactor expansion.
The first identity gives the formula for \(H\), hence the formula for
\(M(H)v\). The second gives \(P(p)^{\mathsf t}H=v\times Tv\).
Now \(M(H)^\#t=(v\times Tv)\times(P(q)^{\mathsf t}H)\), and the result
follows by the vector triple product since \(P(q)^{\mathsf t}H\) is
orthogonal to \(v\). Multiplication by \(M(H)\) gives the formula for
\(F(H)\) when \(t\ne0\). For \(t=0\) both \(H\) and \(G\) vanish.
For the index, take the dot product of \(P(p)^{\mathsf t}H=v\times Tv\)
with \(T^2v\) and use \(P(p)T=f(p)P(q)\). For the last equality observe
\(P(p)T=LP(p)\) and \(P(q)T=LP(q)\) and take the cross product.

Every integral \(t=(x,y,z)^{\mathsf t}\) can occur. For \(x=y=0\) take
\(p=(1,0,0)\), \(q=(0,z,0)\). Otherwise put \(d=\gcd(x,y)>0\),
\(X=x/d,Y=y/d\), choose \(XA+YB=1\), and take
\(p=(Y,-X,0)\), \(q=(zA,zB,-d)\).

## Cubic order

The matrix \(T\) has
\[
 f(p)\det(sI-T)=f(sp-f(p)q),\qquad \det T=f(p)^2 f(q).
\]
The first identity follows on multiplying \(sI-T\) by \(P(p)\) on the left.
The second follows from \(\det(A^\#)=(\det A)^2\) for three by three matrices.
For any integral matrix \(D\) commuting with \(T\),
\[
 J_T(Dv)=\det(D)J_T(v),\qquad
 G_{p,q}(Dv)=\det(D)G_{p,q}(v)\quad\text{if } f(p)\ne0.
\]
Indeed the three orbit columns are all multiplied by \(D\). This applies
in particular to \(D=g(T)\) for polynomials \(g\) and gives a way to preserve
the second factor in (1) along every determinant-one unit orbit.

Here is a precise integral ideal model. Fix \(v_*\) with
\(d=J_T(v_*)\ne0\). Write \(C=C_T(v_*)\),
\(\chi(s)=\det(sI-T)\), \(\mathcal O=\mathbb Z[s]/(\chi)\), and
\(\tau=s\bmod\chi\). Work in the basis \(1,\tau,\tau^2\). Multiplication
by \(\tau\) is the companion matrix
\[
 K=\begin{pmatrix}0&0&\det T\\1&0&-\mathrm{tr}(T^\#)\\0&1&\mathrm{tr}(T)\end{pmatrix}.
\]
For \(g=(g_0,g_1,g_2)\) write \(g(T)=g_0 I+g_1T+g_2T^2\).
We have \(Cg=g(T)v_*\), \(CK=TC\), and
\((g(K)u)(T)=g(T)u(T)\), the latter two identities by Cayley–Hamilton.
In particular \(\det(g(T))=\det(g(K))=\mathrm{Norm}_{\mathcal O/\mathbb Z}(g)\).

The inverse image of \(\mathbb Z^3\) under \(C\) in \(\mathcal O\otimes\mathbb Q\)
is \(d^{-1}I\), where
\[
 I=\{u\in\mathbb Z^3:Cu\in d\mathbb Z^3\}=C^\#\mathbb Z^3.
\]
The second equality follows by multiplying \(Cu=dw\) by \(C^\#\) and
cancelling \(d\). This is an ideal, since \(g(K)C^\#w=C^\#g(T)w\).
It is principal if and only if \(J_T(w)=\pm1\) for some \(w\). In fact
\(C^\#w\) generates \(I\) if and only if the vectors \(g(T)w\) exhaust
\(\mathbb Z^3\), since \(C^\#\) is injective. This is precisely surjectivity
of \(C_T(w)\) on the integer lattice, equivalent to the determinant condition.
If \(f(p)=\pm1\), it is also equivalent to \(G_{p,q}(w)=\pm1\).
Neither irreducibility of \(\chi\) nor invertibility of the ideal is assumed.

## Restrictions on the factors

Reduction of the defining polynomials modulo 3 yields
\[
 G_{p,q}(v)\equiv ab^2 t_3^3,\qquad f(v)\equiv a^2 b\pmod3.
\]
Consequently \(3\parallel F(H)\) forces \(3\nmid f(v)\) and \(3\parallel G\).
Taking \(v=(1,m,0)\) realizes \(f(v)=m\). For \(t=(x,y+mz,z)\),
\[
 H=(-x-my+mz,m(y-z),x-mz),\qquad
 G=m^2 z^3+3xy(x+my-2mz)\quad(m\ne0).
\]
The vectors so obtained are precisely the \(H\) with
\(m\mid H_2,\ m\mid H_1+H_3\), by solving the displayed linear equations.
In particular this universal input cannot give \(G=-1\) for \(3\mid m\).

## Proof of the spacing law

Take \(p=(-2,1,-1)\), \(q=(1,1,0)\), \(v_0=(-1,1,-1)\).
Then \(f(p)=f(q)=f(v_0)=1\),
\[
 A=T=\begin{pmatrix}-5&-9&-6\\3&4&3\\-2&-3&-2\end{pmatrix},
 \qquad L=\begin{pmatrix}-1&-1&0\\1&0&3\\-2&-1&-2\end{pmatrix},
 \qquad (L^\#)^{\mathsf t}=W.
\]
We have \(J_A(v_0)=-3\), \(H_{p,q}(v_0)=(1,1,1)\).
Set \(v_j=A^jv_0\). By (1) and the determinant-one action we obtain
\(X_j=H_{p,q}(v_j)\), \(G_{p,q}(v_j)=-3\), \(n_j=3 f(v_j)\).
Since \(\det W=1\), the triples are primitive.

Writing \(v_j=(a,b,c)\), one always has \(a\equiv-1,\ b\equiv1\bmod3\)
by induction. Direct substitution gives \(f(Av_j)-f(v_j)\equiv6\bmod9\).
For larger displacements use
\[
 A^3=I+3B,\qquad B=\begin{pmatrix}0&-9&-3\\3&12&6\\-1&-6&-3\end{pmatrix},
 \qquad B^2\equiv0\bmod3 .
\]
For \(k\ge1\) one has \(A^{3^k}=I+3^k(B+9D_k)\) with \(D_k\) integral.
Indeed, if \(X=B+9D_k\) and \(X^2=3Y\), then
\[
 (I+3mX)^3=I+9m(X+9(mY+m^2YX)).
\]
Now take \(m=3^{k-1}\). The three entries of \(v_{j+3^k}\) take the form
\(a+9mu,b+9mv,c+3mw\), with \(u\equiv v\equiv-c,\ w\equiv1\bmod3\).
Taylor expansion of the cubic gives
\[
 f(v_{j+3^k})-f(v_j)
 \equiv 9m[2abu+a^2v-(b^2+2ac+2ab)w]\equiv9m\pmod{27m}.
\]
Thus for any nonnegative integer \(l\),
\[
 n_{j+l3^k}-n_j\equiv l\,s_k\,3^{k+2}\pmod{3^{k+3}},
 \qquad s_0=2,\quad s_k=1\quad(k\ge1).
\]
This proves the spacing law by taking \(k\) equal to the order of a nonzero
displacement at 3. To lift a match at precision \(3^{k+2}\) to the next digit,
choose \(0\le l<3\) satisfying
\(l s_k\equiv(n-n_j)/3^{k+2}\bmod 3\), and replace \(j\) by \(j+l3^k\).
Start at \(j=0\), using \(n_0=3\). Uniqueness follows from the spacing law.

## Verification scope

In namespace ThreeCubesResearch.ICN.Tensor, Dec29ICNTensor.lean verifies
the normalized matrices, pairings and cofactor identities, Dec29ICNComposition.lean
the transfer and commuting actions, Dec29ICNOrder.lean the determinant,
characteristic, cyclicity and polynomial action formulas, and Dec29ICNIndex.lean
the restrictions, cross product construction and universal input.
Dec29ICNIdeal.lean checks the companion action, determinant equality,
the lattice description and closure under multiplication, and the principal
ideal criterion directly on triples of integral coordinates.
Dec29ICNPowers.lean, Dec29ICNDelta.lean, Dec29ICNOrbit.lean and
Dec29ICNLinearOrbit.lean give the unit orbit proof, including the linear
transformation in (1), the exact spacing law and unique finite-level
lifting. The change of bases from the earlier presentation, table,
primitivity observation and interpretation of matrix determinants as norms
in a quotient ring are given here by hand.

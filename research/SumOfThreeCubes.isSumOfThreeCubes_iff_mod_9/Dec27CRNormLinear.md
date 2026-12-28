# Linear lift of a projective tangent

Let \(n\) be cube-free, \(v_3(n)=1\), and set \(\theta^3=n\).
For \(Z\in R=\mathbb Z[\theta]\) write \(Z^\#\) for its adjugate and
\(N Z=Z Z^\#\). Suppose \(A_1,A_2,A_3\in R\) satisfy
\[
 W=A_1A_2A_3=s-d\theta,\qquad NA_i=c_i m_i,\qquad
 (c_1,c_2,c_3)=(1,1,3),\qquad \sum m_i=2s,
\]
with integral data and \(d\ne0\). Then \(q_i=s-m_i\) satisfy \(F(q)=nd^3\)
for \(F(q)=\sum q_i^3\). Assume \(\gcd(q_1,q_2,q_3,d)=1,\ 3\nmid d\).
Choose integral \(U,h\) with \(q^2U=-nd^2h\), using the polar notation
\(q^2U=\sum q_i^2U_i\). Define
\[
 f=F(U)+nh^3,\quad g=qU^2-ndh^2,\quad
 q'=fq-3gU,\quad d'=fd+3gh.
\]
These are the standard projective tangent expressions for the tangent
direction \((U,-h)\) at \((q,d)\). If \(d'\ne0\), they again lift to
the three norm equations over \(R\). The lift is **linear** in \(U,h\).
With \(r=\sum U_i,\ D_i=r-U_i\) it is
\[
           B_i=\frac{A_i^\#(r+h\theta)-c_i A_j A_k D_i}{A_i}
                    \qquad(\{i,j,k\}=\{1,2,3\}).
\]
Specifically \(B_1B_2B_3=s'-d'\theta,\ NB_i=c_i(s'-q'_i)\) with
\(s'=\sum q'_i\).

## Integrality

First \(A_j^\# A_k^\#\) is a unit modulo \(A_i\).
Otherwise a maximal ideal containing \(A_i\) and, say, \(A_j^\#\) has
a residue characteristic \(p\) dividing \(NA_i,NA_j\).
At 3 the three \(q_i\) reduce to the same unit by the cube congruence
modulo 9, so \(p\ne3\). We get \(p\mid m_i,m_j\) and
\(q_i\equiv q_j\equiv s,\ q_k\equiv-s\bmod p\). If \(p\mid s\),
all coordinates are divisible by \(p\), so \(p\mid d\) by cube-freeness,
contrary to primitivity. But in the residue field both \(W\) and
\(W^\#\) vanish, impossible as \(W^\#=s^2+sd\theta+d^2\theta^2\)
then reduces to \(3s^2\ne0\).

Multiply the numerator of \(B_i\) by \(A_j^\# A_k^\#\).
The result is \(W^\#(r+h\theta)-3m_jm_k D_i\). Modulo \(A_i\)
it is
\[
  3(s^2r-m_jm_k D_i)+3hnd^2
    =3m_i(m_j D_k+m_k D_j),
\]
where we used \(W^\#\equiv3s^2\equiv3d^2\theta^2\bmod A_i\) and
\(s^2r-\sum D_i m_jm_k=q^2U\). This vanishes as \(3m_i=(3/c_i)NA_i\).
This proves integrality.

## Product and norm

Put \(V=hq+dU,\ t=\sum V_i,\ L_i=t-V_i\). Then
\(q^2V=0,\ F(V)=d^2 d',\ qV^2=d^2g\), and
\[
 B_i=\frac{A_i^\#}{d A_i}(t-W L_i/m_i).
\]
The chord identity (5) in the [common twist argument](Dec27CRThreeNorm.md)
applied to \(q/d\) in direction \(V\) gives
\[
       d^3m_i^2(s'-q_i')=N(m_i V_i-L_i q_i+d L_i\theta).
\]
This proves the asserted norms, including the factor \(c_i\).
For the product use
\[
  \frac{W^\#}{W}\prod_i(t-W L_i/m_i)
           =W F(V)-3(qV^2)t .
\]
Indeed expand and use
\(W W^\#=3m_1m_2m_3,\ W^\#-W^2=3s(s-W)\),
\(F(V)=t^3-3 L_1L_2L_3\),
\(\sum L_i m_j m_k=s^2t-q^2V=s^2t\), and
\(\sum L_iL_jm_k=st^2-qV^2\), with cyclic sums.
Dividing by \(d^3\) proves the product formula.

The linear lift descends to the two-dimensional quotient by \((q,d)\)
of the projective tangent space. The new scale is a binary cubic on
that lattice. This gives no guarantee that it represents one.

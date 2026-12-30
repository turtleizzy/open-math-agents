# A boundary prime and degree at least 90

**Degree theorem.** If a nonconstant triple of rational polynomials has
cube sum of degree at most one, and all three values are integral at
three at a rational argument where the cube sum has 3-adic valuation
one, then the maximum degree is at least **90**.

The proof uses the following obstruction at an arbitrary positive
rational weight and a calculation at the first face of degree 81.
It can constrain polynomial constructions of integral triples. It
leaves open isolated integral representations.

## A local obstruction

Take the notation from [the neighboring faces](Dec30QCJetOuter.md).
In particular,
\[
 x^3+y^3+z^3=3N,\quad N=c+\epsilon T,\quad U=x+y,\quad
 D=(x-y)/2,\quad S=U+z,\qquad v(3)=1.
\]
Here \(c\) is a unit and \(\epsilon=0,1\). For a positive rational
weight \(\rho=a/q\) in lowest terms with \(v_\rho(D)=-2\),
\(v_\rho(U)=0\), and \(v_\rho(z)\ge-1\), put
\[
          m=9D,\qquad p=U,\qquad Z=3z.
\]
Specialize \(T=3^\rho t\) and reduce. The reductions \(\bar m\)
and \(\bar p\) belong to \(\mathbb F_3[V]\), \(V=t^q\).
**They cannot share a simple nonzero root in the variable \(V\).**

Here is a ring version, [proved in Lean](Dec30QCJetHigh.lean).
Let \(A,B\) be integral domains with a surjection \(A\to B\)
of kernel \((\lambda)\), \(\lambda\ne0\). Assume
\(3=\lambda^q w,\ q>0\). In
\[
 m^2 p+Z^3+\lambda^{3q} d p^3=\lambda^{4q} n,                     \tag{1}
\]
the following are incompatible. The image \(\bar m\) is prime,
\(\bar m\mid\bar p\), \(\bar m^2\nmid\bar p\), and
\(\bar m\) divides neither \(\bar n\) nor \(\bar w\).

Indeed \(\lambda\) is prime and does not divide \(m\).
By reduction, \(\bar m\mid \bar Z\), so write
\(Z=bm+\lambda^j R\), starting at \(j=1\).
As long as \(j\le q\), reduce (1) modulo \(m\), cancel
\(\lambda^{3j}\), then reduce modulo \(\lambda\).
This gives \(\bar m\mid\bar R^3\) as the term in \(\bar p^3\)
is divisible by \(\bar m\). Thus \(\bar m\mid\bar R\) and
we can lift to \(j+1\).
[Cancellation](Dec30QCJetBoundary.lean) ·
[First lifts](Dec30QCJetLow.lean)

For \(j>q\), expansion of (1) gives
\[
 p+b^3m\equiv0\bmod\lambda^q,\qquad
 p^3+b^9m^3\equiv0\bmod\lambda^{q+1}.
\]
The first congruence uses cancellation of \(m^2\) modulo
\(\lambda^q\). Also \(\bar m\nmid\bar b\), by the hypothesis
on \(\bar p\). Modulo \(m^2\) we now have
\[
 \lambda^{q+2j}mw b R^2 + \lambda^{3j} R^3
                 \equiv\lambda^{4q} n+O(\lambda^{4q+1}).
\]
If \(3j>4q\), reduction modulo \(m\) and cancellation of
\(\lambda^{4q}\) imply \(\bar m\mid\bar n\), impossible.
Otherwise \(q+2j<\min(3j,4q)\). Cancellation and reduction
give \(\bar m^2\mid \bar m\bar w\bar b\bar R^2\). Hence
\(\bar m\mid\bar R\) and we can again lift. This proves the
incompatibility.

To apply the ring version, let \(f(V)\ne V\) be the monic irreducible
factor of the common root. Choose \(b\) with \(ab\equiv1\bmod q\).
Localize \(\mathbb Z_3[V,V^{-1}]\) at the preimage of the prime
\((f)\) under reduction modulo three, then adjoin
\(\lambda=3^{1/q} t^b\), with \(\lambda^q=3V^b\).
This gives a domain by the Eisenstein criterion at three applied
over \(\mathbb Q_3(V)\) with its Gauss valuation. Reduction modulo
\(\lambda\) maps onto \(\mathbb F_3[V]_{(f)}\).
Any monomial \(3^e T^i\) of nonnegative weight belongs to this ring,
as it equals
\(\lambda^{qe+ai}V^{(i-b(qe+ai))/q}\).
In the specialized equation
\[
                 m^2p+Z^3+27p^3/4=81N,
\]
take \(w=V^{-b},\ d=w^3/4,\ n=w^4N\).
The simple common factor gives exactly the impossible hypotheses.

## Refining the difference of two norms

Let \(A=x+z,\ B=-y-z\) as in the
[pair norm argument](Dec29WildNine.md#pair-sums-and-their-common-scalar).
For a weight \(\rho>0\), set \(\delta=\min(1,\rho)\) for a linear
target and \(\delta=1\) for a constant. We use
\(A=dN_\theta(g), B=dN_\theta(h)\), where
\(\theta^3=3N\) and \(d\) is a common scalar. For a constant,
the scalar can be adjusted since every nonzero element of
\(\mathbb Q_3\) is a norm. Indeed \(N_\theta(\theta)=3c\)
handles valuations. The norms of \(\pm1+b\theta\) cover all units
modulo nine. Every unit \(1+9a\) is a cube by solving
\(z+3z^2+3z^3=a\) over \(\mathbb Z_3\).

If \(v_\rho(A)=v_\rho(B)=m_0\) and
\(v_\rho(A-B)=m_0+w,\ 0\le w<3/2\), the terms in \(A-B\)
at exponents not divisible by three have weight at least
\[
                   m_0+w+\min(\delta,1-2w/3).                    \tag{2}
\]
To see this, give \(\theta\) weight \(1/3\) in the three-term basis,
and write \(v(g)=v(h)=M,\ v(g-h)=M+t\), \(t\ge0\). Then
\(m_0=v(d)+3M\), by the single norm estimate.
By [polarization](Dec30QCJetNorm.lean) each term of
\(A-B-dN_\theta(g-h)\) contains a factor three and at least
one component of \(g-h\). Its weight is at least \(m_0+1+t\).
If \(t\ge1/2\) this contradicts \(w<3/2\), so \(w=3t\).
Now apply the single norm estimate to \(dN_\theta(g-h)\).

## The first two possible degrees

Assume all degrees are at most 89. As in the
[earlier proof](Dec29WildNine.md), translate and scale so the
integral argument is zero and the first weight \(r>1/2\).
The same pair \(x,y\) has opposite leading terms at infinity
and at all positive weights below \(r\). For the linear case
use the argument there at every weight of the variable \(3N\).
Consequently
\(\deg D>\deg U,\ 3\deg S=2\deg D+\deg U\), by comparing top
degrees. Thus \(\deg U\le86\). In the projected variable
\(V=T^3\) the bounds on \(D^\flat,U^\flat,S^\flat\) are
\(29,28,29\), respectively. As before, \(g^\flat\) denotes
\(\sum g_{3i}V^i\).

By the denominator restriction the largest exponent active on
the first face is \(27h,\ h=1,2,3\). First take \(h=1,2\)
and \(r=A/(27h)\). We adapt the
[argument through degree 83](Dec30QCJetOuter.md#the-first-tie-through-degree-83).
The new bound on the order-one correction \(e_1\) for \(h=2\)
is 11, since \(d_1=\kappa^{-1}d e_1\).
There is just one new possible exponent, 11.
Its occurrence requires \(11A\equiv1\bmod18\), or
\(A\equiv5\bmod18\), and gives a term of projected degree
29 in \(D^\flat\) of weight \(1/18\). It yields the first tie,
since all weights are in \(\frac1{18}\mathbb Z\) and all jumps
in projected degree are at most 11. At that tie
\(3\rho\equiv3/11\bmod1,\ k=-v_\rho(D)=1/11\), and
\(\rho\ge1/2\). Thus \(l=-v_\rho(U)=0\) by projection and
\(0\le l<k\). The [support theorem](Dec30QCJetOuter.md)
requires every active exponent of \(D^\flat\) to be a multiple
of nine, impossible.

The earlier coefficient proof now applies unchanged. It gives
\(A\equiv5\bmod9\), and a tie by \(k=1/2\). The endpoint
\(k=1/2\) is excluded by the same root lifting as there.
At a strict first tie let \(j\) be the increase in projected
degree and \(k=k_0/j\). Then
\[
  2k_0<j,\quad j+9h\le29,\quad k_0\equiv5j\bmod9.
\]
For \(h=2\) only \(j=11,\ k_0=1\) is possible, just excluded.
For \(h=1\) the possibilities are
\(j=2k_0+9,\ 1\le k_0\le5\), or \((j,k_0)=(20,1)\).
The reduced denominator of \(3\rho\) is \(j\), from
\(3\rho=(A-k)/9\). As before \(v=jl\) is an integer and
\[
              0\le v<k_0,\qquad j\equiv2k_0+v\bmod3 .
\]
If \(v=0\) the support theorem is impossible. Otherwise
\(v=3,\ j=17,19\). Now \(3\rho\equiv(j+1)/(2j)\bmod1\).
The lowest active exponent \(i\) of \(U^\flat\) satisfies
\(j\mid i+6,\ i\le28\). Hence \(3\nmid i+18\), contradicting
the leading equation \(Q^3+PM^2=0\), where \(Q,P,M\) are
the projected initials of \(S,U,D\) and \(M\) starts at
degree nine.
[Checks on the arithmetic](Dec30QCJetNinety.lean)

## The degree 81 face

Write \(r=A/81\). Let \(\lambda^{27}=3\), substitute
\(V=\lambda^A Y\), and set
\[
       P=-U^\flat/\kappa,\qquad M=\pm D^\flat,\qquad
       Q=S^\flat/(\kappa\lambda^9)
\]
at this argument. Here \(\kappa=\pm1\) is the common residue at
zero, and we make the reduction of \(M\) monic. Initially
work through order 13 in \(\lambda\), in characteristic three.
The projected identity is
\[
 Q^3-PM^2+P^3+\lambda^9P^2Q+\lambda^{18}PQ^2=1 .                \tag{3}
\]
Indeed the moving term drops out, and the omitted contributions
from \(S^3/3\) have weight at least \(3\delta-1>1/2\) for the
pure cube and at least \(2\delta+1/3\) for mixed terms after
projection. In the other products at least two omissions are
required, of weight at least \(2\delta\). This also justifies
(3) through order 26 if \(r\ge2/3\). Replacing \(1/4\) by 1
and \(c/\kappa\) by 1 costs at least order 27.

The possibility \(9\mid A\) is excluded by the first denominator.
If \(3\mid A\), work instead in \(\mu=\lambda^3\) through order
four. Write \(\alpha=A/3\). The reductions must be
\[
                  P_0=1+Y^{18},\quad M_0=Y^{27},\quad Q_0=Y^{24}.
\]
For the verification put \(W=Y^9\), so
\(P_0=1+aW+bW^2,\ M_0=uW+vW^2+W^3\).
The exponents in \(P_0M_0^2-P_0^3+1=Q_0^3\) belong to
one nonzero class modulo three in \(W\). Setting coefficients
3 and 6 to zero, and either 2 and 8 or 4 and 7 to zero,
forces the displayed shape by
[the finite residue check](Dec30QCJetNorm.lean).
In particular \(\alpha\equiv2\bmod3\).

For the coefficients of \(\mu^i\), \(i=1,2\), comparison gives
\(M_i=M_0 R_i,\ P_i=P_0R_i,\ \deg R_i\le2\). Indeed the two
leading polynomials are coprime. At order two one may first
subtract the common scaling by \(1+\mu R_1\), whose cube has
no terms of orders one and two. By the exponent congruences
\(R_1\) can only be a multiple of \(Y^2\), with
\(2\alpha\equiv1\bmod9\) if nonzero. At order three, modulo
\(Y^{27}\), we get
\[
                      Q_1^3+R_1^3+P_0^2Q_0=0 .
\]
The supports of \(R_1,Q_1\) are disjoint since the latter
has \(\alpha i\equiv4\bmod9\) on its exponents. Thus \(R_1=0\)
and \([Y^8]Q_1=-1\). At order four,
\(Y^{27}\mid P_0^2Q_1\), impossible.

## Lifting the monomial face

Suppose \(3\nmid A\). Now the leading terms and congruences are
\[
  P_0=1,\quad M_0=Y^{27},\quad Q_0=Y^{18},\quad A\equiv2\bmod3,
\]
\[
  Ae\equiv i\bmod27\quad (M_i,P_i),\qquad
  Ae\equiv i+9\bmod27\quad (Q_i),                                \tag{4}
\]
for an exponent \(e\) at order \(i\) in \(\lambda\).
Put \(R=M-PY^{27}\). In (3) replace \(-PM^2\) by
\(-P^3Y^{54}+P^2Y^{27}R-PR^2\).
Also, on differentiating in \(Y\), the cofactor
\((PM^2)'/M\) starts at order at least 10. Indeed the right
hand side for \((PM^2)'\) starts there as \(Q_0'=P_0'=0\),
and \(M_0\ne0\).

At orders one and two we have \(R_i=0\), so \(\deg P_i\le2\).
At order three,
\[
      Y^{27} R_3+P_1^3(1-Y^{54})+Q_1^3=0.
\]
By (4) the low terms force \(P_1=0\). At order ten in the
derivative equation, \(Y^{27}\mid Q_1'\). All exponents of
\(Q_1\) are \(2\bmod3\), and degree 29 would give degree
87 in the last display while \(\deg R_3\le55\). Hence \(Q_1=0\)
and \(R_3=0\). Likewise \(R_4=R_5=0\). Now orders six and
eleven give \(P_2=0,\ Y^{27}\mid Q_2'\). The exponents of
\(Q_2\) are \(1\bmod3\) and degree 28 is too large by order
six. Hence \(Q_2=R_6=0\).

At orders seven and eight again \(R_i=0\). We have \(P_3=0\)
by (4) and \(\deg P_3\le2\). Order nine gives
\[
              Y^{27}R_9+Q_3^3+Y^{18}=0 .
\]
Thus \(Q_3=-Y^6\), since the exponents occupy a single class
modulo 27. We have \(R_9=R_{10}=R_{11}=0\).
At order 12,
\[
           Y^{27}R_{12}+P_4^3(1-Y^{54})+Q_4^3-Y^6=0 .
\]
At order 13 in the derivative, \(Y^{27}\mid(Q_4-Y^{18}P_4)'\)
since \(R_i=0\) through order three and \(P_1=P_2=P_3=0\).
All exponents here before differentiation are \(2\bmod3\),
and order 12 excludes degree 29. Hence \(Q_4=Y^{18}P_4\).
It follows that \(P_4=Y^2,\ Q_4=Y^{20},\ R_{12}=0\).
In particular \(A\equiv2\bmod27\).

Now \(A\ge56\), so (3) holds modulo \(\lambda^{27}\).
The [following solution](Dec30QCJetShape.lean) agrees with
all the terms just found,
\[
 \begin{aligned}
   P&=1+\lambda^4Y^2,\\
   M&=P(Y^{27}-\lambda^{18}Y^9),\\
   Q&=P(Y^{18}-\lambda^3Y^6-\lambda^{12}Y^{24}).
 \end{aligned}                                                    \tag{5}
\]
It uniquely specifies \(M,P\) through order 26 and \(Q\)
through order 17. Indeed take the first differing order for
\(M,P\) and compare with nine plus the first differing order
for \(Q\). At the smaller order \(i\le26\), write the
differences as \(m_i,p_i,q_{i-9}\), using zero when absent.
Then
\[
           Y^{27}(m_i-Y^{27}p_i)+q_{i-9}=0.
\]
The first possible difference for \(Q\) is at order at least
five, so its cube has no effect here. By (4), \(q_{i-9}\) has
degree less than 27 when present. Thus \(m_i=Y^{27}p_i\),
forcing \(\deg p_i\le2\), impossible for a nonzero term at
\(13\le i\le26\). This proves uniqueness.

## Reaching the boundary

Take \(\rho=(A-2)/81\ge2/3\), with denominator one or three.
All projected degrees \(j\) lose weight \(2j/27\) in passing
from \(r\) to \(\rho\). By (5) and the support of the initial
terms of the two large pair sums we have
\[
                  v_\rho(D)=-2,\qquad
                   \overline{9D}=\pm t^{81}(1+t^6).
\]
For clarity, any unlisted term of \(D^\flat\) had weight at
least one at \(r\), too high to contribute. At \(\rho\) the
initial terms of \(D\) are projected since the two large
pair sums have the same nonzero initial form as \(D\).

Since \(U\) is a norm up to a scalar, all its initial exponents
are multiples of three. Thus \(l=-v_\rho(U)\) is either zero
or one, and \(s=v_\rho(S)=(-3-l)/3\). For both values
\(v_\rho(2S-U)=s\), so (2) applies with \(w=s+2\).
It shows \(S\) has only projected initial terms too.
Hence \(s\) is integral and \(l=0,\ s=-1\).

Use (5) to compute \(Z=3z\) at this minimum. Up to sign
\(\kappa\), its reduction has the form
\[
             t^{54}(1+t^6)(1-t^{18}) + t^{81}(a+b t^3+d t^6).
\]
Indeed \(3U\) vanishes on reduction. In \(S^\flat\) all
weights below one at \(r\) are determined through order 17
of \(Q\), and the higher weights can only contribute at
projected degrees 27 through 29. Since
\(\bar Z^3=-\bar U\overline{9D}^2\), with \(\deg\bar U\le84\)
by projection, the last coefficient \(d\) vanishes. Both roots
of \(1+t^2\) must be roots of \(\bar Z\), giving \(a=b=0\).
It follows that
\[
                   \bar U=-\kappa(1+t^6)(1-t^{54}).
\]
If \(\rho\) is integral, the
[unramified criterion](Dec29FXWildTwo.md) already excludes
this minimum. Otherwise \(V=t^3\), and \(1+V^2\) occurs
exactly once in both \(\overline{9D}\) and \(\bar U\).
The local obstruction at the start finishes the proof.

## Verification scope

With common prefix `Dec30QCJet` the new modules are
`Boundary Low High` in order, plus `Ninety Shape Norm`
independently. All use Mathlib. The named Lean 4.33.1
results were checked using only `propext`, `Classical.choice`
and `Quot.sound`. They include the abstract local obstruction,
the mixed norm identity, finite arithmetic, and the jet
identity (5). The valuation steps, ring specialization,
coefficient extractions, uniqueness and combined degree
theorem are paper arguments.

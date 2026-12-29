# Unbounded Hesse incidences at every prescribed nonzero level

For each signed integer \(n\ne0\), there exist integers \(P,Q,d,Z\) with
\[
 P^3+Q^3+3ZPQd=nd^3,\quad d\ne0,\quad 3\mid d,\quad
 \gcd(P,d)=\gcd(Q,d)=1,\quad |Z|\ \text{arbitrarily large}.
\]
We can prescribe \(Z\equiv n/3\bmod 3\) when \(3\mid n\), and \(Z\equiv0\bmod3\) otherwise.
Consequently for every \(n\not\equiv\pm4\bmod9\), the residual \(n-Z^3\)
is a sum of two cubes modulo 9. This supplies the Hesse side of the
[circulant incidence](Dec26MACirculant.md). An integer solution
\(X^3+Y^3=n-Z^3\) is still required.

## Alternating divisibilities

Set \(m=n^2\). Use states \((a,b,w,e)\) with \(1\le a\le b,\ mb\ge9,\ e\in\{2,4\}\) and
\[
 a\mid m^e b^6-1,\qquad a^6-1=mbw.
\]
Start with \(a=1,w=0,e=2\), and \(b=1\) if \(3\mid n\), or \(b=9\) otherwise. The step is
\[
 A=(m^e b^6-1)/a,\qquad V=(A^6-1)/(mb),\qquad (a,b,w,e)\mapsto (A,V,b,6-e).
\]
Since \(aA\equiv-1\bmod mb\) and \(a^6\equiv1\bmod mb\), \(V\) is integral.
Also \(mbV\equiv-1\bmod A\) and \(m^e b^6\equiv1\bmod A\), so
\(m^{6-e}V^6\equiv1\bmod A\). For growth,
\(m^e b^6-1\ge 2mb^2\) and hence \(A\ge2mb\).
This gives \(A^6-1\ge A^3\ge2Amb\), whence \(V\ge2A\).

Throughout \(9\mid mb\) and \(V\equiv-w\bmod9\).
Indeed \(a^6\equiv1\bmod9\), and
\[
 a^6 V+w=\frac{(m^e b^6-1)^6-1}{mb}
\]
is divisible by \(m^{e-1}b^5\), a multiple of 9. When \(3\nmid n\)
both \(b,w\) stay divisible by 9. When \(3\mid n\) and \(e=2\), \(b\)
alternates between \(1\) and \(-1\) modulo 9 and \(w\equiv0\bmod9\).
In both cases \(a\equiv1\bmod9\) at even steps and \(A\equiv-1\bmod9\).

## Constructing the incidence

Use any state with \(e=2\). When \(3\mid n\) choose \(s=\pm1\)
so that \(sb\equiv1\bmod3\). Otherwise take \(s=1\). Set
\[
 v=sV,\quad P=A,\quad d=nv,\quad Q=m^2v^3-P^3,\quad
 E=-sb+2mv^2P^3-m^3v^5,\quad Z=\frac{nE}{3P}.
\]
Expansion gives \(1-Q^2=mvE\). Also \(P\mid m^4 v^6-1\) and
\(\gcd(P,mv)=1\), so \(P\mid E\).
When \(3\mid n\), \(E\equiv P\equiv-1\bmod3\), giving
\(Z\in\mathbb Z\) and \(Z\equiv n/3\bmod3\). Otherwise
\(9\mid E\) and \(3\nmid P\), giving \(3\mid Z\).
In particular \(3ZPd=1-Q^2\), so
\[
 P^3+Q^3+3ZPQd=P^3+Q=nd^3 .
\]
Coprimality follows from \(\gcd(P,mv)=1\) and \(Q\equiv-P^3\bmod d\).
Finally \(V\ge2P,\ 2|Q|\ge m V^3,\ |Q|\ge8\), whence
\[
 3|n|PV|Z|=|Q|^2-1>6|Q|\ge3m V^3\ge3|n|PV^2 .
\]
Thus \(|Z|>V\), proving unboundedness.

## Formal scope

The [step](Dec26MAClusterStep.lean), [orbit](Dec26MAClusterOrbit.lean),
[orientation and incidence](Dec26MAClusterLift.lean), and
[unboundedness](Dec26MAClusterGlobal.lean) are checked in Lean.
**ThreeCubesResearch.Cluster.arbitrarily_large** even gives \(9\mid d\)
and \(27\mid 3Z-n\) when \(3\mid n\).
**ThreeCubesResearch.Cluster.local_pair** proves the final statement
about two cubes modulo 9. In particular this construction supplies
no claim about lifting a pair at this particular \(Z\) to integers.

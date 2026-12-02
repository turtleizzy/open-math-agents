# Preserving the specified old third coordinate

Fix any integer \(d\) prime to three and any \(w\) divisible by three. The old target and old numerators are
\[
 n=w^3+3d(u^2-9du+81d^2),\qquad (u+9d,18d-u,3w).
\]
There are unbounded primitive \(u\) at these exact \(d,w\) for which \(n\) has an integral representation of total \(S=w+9d\).

Choose an odd \(c\equiv-d\pmod3\), and put \(p=1+dc\), \(s=2c+dc^2\). Start at \(t=6d+w-s\), \(u_*=3t\). A representation at this start is \((6d-t,w,t+3d)\). Hold the first pair sum \(s\) and the last output \(z=t+3d\) fixed. For \(U=2u-9d\), \(V=x-y\), the equation in this plane holds precisely when \(dU^2-sV^2\) retains its initial value. Set
\[
 U_*=27d+6w-6s,\qquad V_*=s-2w,\qquad
 U=pU_*+sV_*,\quad V=dU_*+pV_*.
\]
As \(p^2-ds=1\), the norm is unchanged. The three integers \(u=(U+9d)/2\), \(x=(s+V)/2\), \(y=(s-V)/2\) give the claimed outcome. Modulo three one has \(p=0\), \(s=-d\), \(U=s^2=1\), so \(u\) is primitive. Taking \(c=3+2d+6b\) gives a quartic \(U(b)\) with leading coefficient \(6^4d^2\), proving unboundedness. For example, \(d=1,w=3,b=0\) gives \(u=17\), \(n=678\), the output \((22,13,-23)\), and the old triple \((26,1,9)\). [Lean proof](RamifiedTransverse.lean)

## Local approximation of the remaining input parameter

More generally, allow odd \(q\) prime to three, set \(p=1+dq^2c\), \(s=2c+dq^2c^2\), and use the matrix with rows \((p,sq)\) and \((dq,p)\). For a prescribed \(u_0\), write \(U_0=2u_0-9d\), \(h=w/3\). Suppose \(hd\ne1\pmod3\) and for some \(e\in\{1,-1\}\) one has
\[
 d^2U_0e^3-6hde^2-1\equiv0\pmod9.
\]
The same construction realizes \(u\equiv u_0\pmod{3^k}\) at the exact specified \(d,w\) for every \(k\).

Indeed \(P(q)=d^2U_0q^3-6hdq^2-1\) has an odd root to arbitrary ternary precision. Substitute \(q=e+6b\). The difference \((P(e+6b)-P(e))/9\) is congruent coefficientwise to \(2(d^2U_0e^2-4hde)b\) modulo three. Its slope is a unit by the two hypotheses. Next choose an odd \(c\) with \(p=1+dq^2c\equiv0\) to the same precision. The norm equation gives \(dsq^2\equiv-1\), hence \(d^2q^3U\equiv1+6hdq^2\equiv d^2q^3U_0\). The factors \(2,d,q\) are all units there. [Local lifting proof](RamifiedTransverseLift.lean)

The displayed condition modulo nine is necessary for any fixed-total solution for a primitive \(u_0\). All three outputs are \(d\pmod3\). Their complementary pair sums are \(-d\pmod3\), have sum \(2S\), and have product \((S^3-n)/3\). Expanding that product modulo nine gives \(u_0^2\equiv-2d^2-2wd\pmod9\). Equivalently \((d^2 U_0)^2\equiv(1+2wd)^2\pmod9\). Two units modulo nine with the same square differ by a sign, giving the required \(e\).

For the exact target the fixed-total test factors
\[
 K=(S^3-n)/3=d(3w+18d-u_0)(3w+9d+u_0).
\]
An integral representation of total \(S\) exists exactly when three integer factors of \(K\) sum to \(2S\). For primitive \(u_0\) none of these three displayed factors vanishes, so this test is finite. Other totals are possible. Neither congruence approximation nor failure of one total decides the full conjecture. [Fixed-total criterion](RamifiedTotalSum.lean)

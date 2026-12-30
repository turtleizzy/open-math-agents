# Two small sections on levels divisible by three exactly once

Every \(n\) with \(v_3(n)=1\) has a rational representation by three cubes with **exact denominator coprime to \(6n\)**, all of whose primes are \(1\bmod3\). This denominator is \(O(|n|^8)\). A second representation is integral at three with denominator \(O(|n|^7)\). Both come from sections with maximum numerator degree nine. This improves the degrees for a marked argument of valuation one in [the earlier small section](Dec29AGIShort.md). These are rational representations. For general \(n\) both denominators can exceed one.

After negating if needed write \(n=3k,\ k=1+3w,\ w\in\mathbb Z\). Define
\[
\begin{aligned}
 C&=3w^2+3w+1=(k^2+k+1)/3,\\
 E&=9w^4-9w^3-3w^2+3w+1=(k^4-7k^3+12k^2+2k+1)/9,\\
 L&=6w^3-3w-1=(2k^3-6k^2-3k-2)/9,\\
 A&=9w^3-6w-2,\qquad B=-9w^3+3w+1,\\
 J&=36w^4+45w^3+42w^2+21w+4 .
\end{aligned}
\]
In [the moving split chart](Dec29AGISplitChart.md) use \(u=r=1\). Its \(h,M,D,P,Q,R\) become \(3(k-1),27C,81C,-81k,243L,81k^2\), respectively. The split source is
\[
        (a,b,c_0)=(A,B,k^2)/C.
\]
In particular
\[
\begin{aligned}
 A+B&=-k,& A-B&=3L,&
 AB(A+B)+k^6&=3kC^3,\\
 A^2+AB+B^2&=3CE,& k^2+3L^2&=4CE,&
 k^5+3L^2&=CJ .
\end{aligned} \tag{1}
\]
Here \(C,E>0\) by the formulas for \(C\) and \(4CE\). We have
\[
       (CE,3k)=1,\qquad (C,E)=1 .
\]
For the first assertion use the polynomials in \(w\) modulo three and the polynomials for \(3C,9E\) modulo \(k\). For the second use \(E=(3w^2-6w+4)C-(k+2)\) and \(C-w(k+2)=1\).

## The split denominator

Use the transfer preserving \(c_0\) in the moving chart. The result is \((x,y,z)/d\) where
\[
\begin{aligned}
 d&=C^2 E,\qquad z=k^2 CE,\\
 x&=-81w^9+243w^7+81w^6-162w^5-108w^4+9w^3+27w^2+9w+1,\\
 y&=81w^9-81w^5-54w^4+18w^3+27w^2+9w+1 .
\end{aligned}
\]
Indeed the pair sum is \(3ab(a+b)/(a^2+ab+b^2)\), and the difference is \((a-b)(a+2b)(2a+b)/(3(a^2+ab+b^2))\). Thus
\[
 x^3+y^3+z^3=3kd^3,\qquad
 x+y=-kAB=-k(k^2-3CE).
\]
The pair sum already has reduced denominator \(d\). For any prime \(p\mid CE\), (1) gives \(A^2+AB+B^2\equiv0\) with \(A+B\not\equiv0\bmod p\). Therefore \(B\) is a unit and \(A/B\) has order three modulo \(p\), since \(p\ne3\). This proves the support claim, including oddness.

The formula gives a family with the same support property and arbitrary further exclusions except for a possible seven. Let \(S\) be any finite set of primes, and assume \(7\notin S\) or \(k\not\equiv3,4\bmod7\). Take \(b>1\) an integer coprime to \(6k\) and to \(S\), with all prime factors \(1\bmod3\). Use the preceding construction at \(k'=k b^3\) and divide its triple by \(b\). Write \(d'\) for the denominator at \(k'\). For every prime dividing \(b\), both \(x,y\) are units at \(k'\). Indeed substituting \(w=-1/3\) modulo that prime gives \(x=1/243,\ y=-1/243\). Also \((d',b)=1\). Thus the new denominator is exactly \(b d'\), still prime to \(6k\) and supported on primes \(1\bmod3\).

To choose \(b\), for \(p\in S\), \(p\equiv1\bmod3\), \(p\nmid k\), avoid the zeros of
\[
        f(s)=(s^2+s+1)(s^4-7s^3+12s^2+2s+1)
\]
at \(s=kb^3\bmod p\). For \(p\ge31\) there are more than six possibilities for \(s\). At \(p=7,13,19\) the roots are respectively
\(\{2,3,4\},\{2,3,9,11\},\{7,11,12,18\}\). At 13 and 19 no cube coset is contained in the root set, and at seven the only coset contained is \(\{3,4\}\). These checks are direct.

Each required nonzero residue for \(b\) can be realized as \(i^2+ij+j^2\) modulo its prime, since the form splits there as two independent linear factors. Use the Chinese remainder theorem on \(i,j\), prescribing \((1,0)\) at two, three and all remaining primes dividing \(k\) or belonging to \(S\). One can require \((i,j)=1\) by fixing a nonzero \(j\) first and then requiring \(i\equiv1\) at any additional prime dividing \(j\). For arbitrarily large such \(i\), put \(b=i^2+ij+j^2\). The same order-three argument proves the prime support of \(b\). In particular when \(k\not\equiv3,4\bmod7\), the construction gives arbitrarily many pairwise coprime exact denominators having the stated support. The exception at seven concerns this construction only.

## The degree-seven denominator

Instead use [the rotation transfer](Dec26GCRotate.md) with \((a,b,c_0)=(A,B,k^2)/C,\ t=L/k^2\). Its result has the form
\[
   (X,Y,Z)/T =
   \frac{(B k^5-3L^3,\ A k^5+3L^3,\ k^2 C J)}{k^5 C}.
\]
Here the simplification in the third entry uses (1). In particular
\[
       X^3+Y^3+Z^3=3kT^3,\qquad X+Y=-k^6 .
\]
The reduced denominator is
\[
      \frac{|k|^5 C}{g},\qquad
      g=\begin{cases}
         1&k\text{ odd},\\
         32&2\parallel k,\\
         8&4\mid k.
      \end{cases}
\]
Indeed the pair sum has reduced denominator \(C\). At odd primes dividing \(k\) the integer \(L\) is a unit by \(9L\equiv-2\bmod k\). At two if \(2\parallel k\) then \(4\mid L\); (1) implies \(16\mid J\), so \(32\mid X,Y,Z\). If \(4\mid k\) then \(2\parallel L\), so \(v_2(X)=v_2(Y)=3\), and \(Z\) is divisible by eight. This proves the formula. The common part of the two exact denominators is precisely \(C\). The third coordinates alone have coprime reduced denominators since they are \(k^2/C\) and \(J/k^3\).

The [Lean file](Dec29AGISplitSeven.lean) proves the two cubic identities, the pair sums, positivity of \(C,E\), the coprimalities, exactness of \(d\) and the order-three conclusion for every prime dividing \(d\). The scaling argument and the exact cancellation of powers of two for the second formula are paper proofs.

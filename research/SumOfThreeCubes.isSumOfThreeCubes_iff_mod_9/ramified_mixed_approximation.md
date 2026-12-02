# Primitive integer outputs converging to 114 at 3 and 7

For **every** $A,B\ge1$ the same primitive input pair supplies arbitrarily large integer targets $n\equiv114\pmod{3^A7^B}$ with explicit integer three-cube representations of both $n$ and $27n$. Write
\[
(u,d,J)=(16241912,3223685,6483483),\quad a=J-d=3259798,\quad h=J-2d=36113.
\]
The first square holds, and $D=d(u^2-3du+9d^2)=645551257607886359165$. The two old numerator coordinates $u+3d$ and $6d-u$ are coprime. The alternate pairing uses $v_0=J+3d$, $r_0=J$. For $N=ah$ the following integers solve $P^2-NQ^2=1$.
\[
P=112912302464868354504355115398318562833912186085,\qquad
Q=329089582757717065374549333391887205202274.
\]
Let $P_k+Q_k\sqrt N=(P+Q\sqrt N)^k$. Write $(v,r)=(P_kv_0+hQ_kr_0,aQ_kv_0+P_kr_0)$, and put $w=(r+h)/2$. At every exponent $k$, the positive integer $n=w^3+D$ has the output triple $((a+v)/2,(a-v)/2,w-h)$. The old triple is $(u+3d,6d-u,3w)$. These assertions follow from the norm identity and the initial four cubes; $P$ is odd and $Q$ is even so both halves are integral. All matrix entries are positive and the initial vector is positive, so $w$ grows strictly. Every target in this fixed orbit is odd: $r\equiv3\pmod4$ throughout, $h\equiv1\pmod4$, and $D$ is odd. The orbit also has $D>114$ and $w>0$. [Seed and orbit](RamifiedMixedApproximation.lean)

## Digit lifting in the exponent

Restrict to $k=24t$, $t\ge0$. Write $C=114-D$. At 7 one has $v_7(C)=3$ and $C/343\equiv1\pmod7$, so Hensel's lemma supplies a seven-adic cube root of $C$. Put $P'=P_{24}$, $Q'=Q_{24}$. Here $P'\equiv1\pmod{49}$, $7\nmid Q'$, $49\mid h$, and $a v_0$ is a unit at 7. Consequently $v$ stays congruent to $v_0$ modulo 7 throughout the restricted orbit. For every $j\ge0$,
\[
v_7(Q_{24\cdot7^j})=j,\qquad v_7(P_{24\cdot7^j}-1)\ge2+2j.
\]
For the first equality take the seventh power in the quadratic ring. The coefficient of $\sqrt N$ is $7p^6q+35p^4Nq^3+21p^2N^2q^5+N^3q^7$, with first term of exactly one higher valuation than $q$ and every other term more divisible. For the second use $(p-1)(p+1)=Nq^2$ and $p\equiv1\pmod7$. Replacing $t$ by $t+7^j$ therefore changes $w$ by exactly valuation $j$. As the digit ranges from 0 to 6, the leading difference modulo $7^{j+1}$ is a fixed unit times that digit, because $v\equiv v_0\pmod7$. Hence the orbit attains every desired residue of $w$ modulo every power of 7, including residues of the cube root of $C$.

At 3 we have $v_3(Q')=2$, $P'\equiv1\pmod3$, $v_3(v_0)=1$ and $3\mid r_0$. These properties of $v,r$ persist as $t$ varies, with $v\equiv v_0\pmod9$. Cubing $p+q\sqrt N$ gives $3p^2q+Nq^3$ for the $\sqrt N$ coefficient. For every $j\ge0$ this yields
\[
v_3(Q_{24\cdot3^j})=2+j,\qquad v_3(P_{24\cdot3^j}-1)=4+2j.
\]
The second identity uses that $N$ and $p+1$ are units at 3. A step of $3^j$ in $t$ changes $w$ by exactly valuation $3+j$, with the leading difference linear in the digit modulo $3^{4+j}$. Since $3\nmid w$, its cube changes by exactly valuation $4+j$, again with fixed nonzero leading step modulo $3^{5+j}$. The seed satisfies $w_0^3\equiv C\pmod{81}$. Thus the restricted orbit lifts that equality to any power of 3.

At precision $(A,B)$ the choices of $t$ occupy a class modulo $3^{\max(A-4,0)}$ and a class modulo $7^B$, respectively. The Chinese remainder theorem combines them and gives arbitrarily large exponents. The orbit, seed identities, and one actual integer output at simultaneous precision $A=B=32$ are formalized in Lean. The last theorem uses exact modular binary powering; its exponent has more than forty decimal digits. The general valuation and digit-lifting proof here is external to Lean. Running **python3 ramified_mixed_approximation.py** constructs exponents and verifies the modular output directly by binary powering. For example, at $A=B=8$ it returns $t=17027439$ modulo $466948881$. [Algorithm and deterministic checks](ramified_mixed_approximation.py)

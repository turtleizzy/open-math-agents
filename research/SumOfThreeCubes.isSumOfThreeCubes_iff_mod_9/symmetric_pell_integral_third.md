# Integral third coordinates from a fractional symmetric point

Suppose the fixed integer $n$ admits a rational point $(A,A,B)/d$, so $2A^3+B^3=nd^3$. The third coordinate in the source is allowed to be fractional. Set

$$
H=2A^3+B^3,\quad J=4A^3(A^3+B^3),\quad \Delta=3(4A^6-B^6).
$$

Assume $A,B,d\ne0$, $A^2\ne B^2$, and $\Delta>0$. This is a nonsquare integer. In fact $W^2=\Delta M^2$ for $M\ne0$ would give

$$
(3MB^3+W)^3+(3MB^3-W)^3=(6MBA^2)^3.
$$

Fermat’s theorem for exponent three would force $W=\pm3MB^3$ and then $A^2=B^2$. This also proves nonsquareness for all positive square multiples of $\Delta$. [Lean nonsquareness proof](SymmetricPellThird.lean)

## The specialization

Take $L^2-\Delta T^2=1$, $T\ne0$, and put $U=H(1+3JT^2)$. The three rational coordinates have third coordinate $z=U/(dB^2)$. The first two coordinates are

$$
x,y=\frac{3B^3T(H-U)\ \pm\ (U-B^3)L}{6A^2 B^3 T d}.
$$

Direct expansion gives $x^3+y^3+z^3=n$. These points lie on the tangent plane at the symmetric source. The third coordinate is integral precisely when

$$B^2\mid nd^2 L^2.$$

Indeed $1+3JT^2-L^2=3B^3(4A^3+B^3)T^2$. For $n,d,J>0$, one positive Pell unit meeting the divisibility condition supplies arbitrarily large integer $z$. To see this, take $M$ a large multiple of $B^2$. Pell's theorem supplies $P^2-\Delta M^2Q^2=1$ with $P,Q>0$. The product of the old unit and $P+MQ\sqrt\Delta$ has real coordinate congruent to $LP$ modulo $B^2$ and arbitrarily large positive coefficient of $\sqrt\Delta$. [Lean criterion and unbounded specializations](SymmetricPellThirdGeneral.lean)

When $B$ is coprime to $nd$, the divisibility condition is $B\mid L$. For a given positive fundamental norm-one unit, testing its powers modulo $|B|$ until the pair returns to $(1,0)$ is a finite decision procedure for this particular Pell orbit. The positivity and congruence lemmas written in Lean only require one successful unit.

## Families with all three source coordinates fractional

If $B=1$, $A>1$ and $d>0$, the divisibility condition holds automatically. Every $n=(2A^3+1)/d^3$ that is integral has infinitely many integral third coordinates with rational companions. This construction assumes only the exhibited rational seed at $n$.

* For $d=5$ take $A=158+250k$ for any $k\ge0$. The first three targets are $63109,1086677,4558245$.
* For the split prime $d=31$ take $A=21748+59582k$. The first target is $690562335$. In both families every coordinate of $(A,A,1)/d$ has denominator $d$ in lowest terms.

The particular companions on this orbit cannot both be integral once $T>2A^3$. Their difference would imply $T\mid(H(1+3JT^2)-1)L$, and $\gcd(L,T)=1$ by the Pell equation. Thus $T\mid H-1=2A^3$. The existence and nonintegrality statements are both Lean theorems. [Lean proofs and the two progressions](SymmetricPellThird.lean)

For a third numerator other than a unit, the symmetric seed $(71,71,-13)/5$ has target $5709$. Here $\Delta=1537188926625$. The continued fraction for $\sqrt\Delta$ supplies a positive norm-one unit after 3474 convergents, with $(L,T)\equiv(0,8)\pmod{13}$. Its two exact coordinates are recorded in hexadecimal in the certificate. Lean directly verifies their norm, positivity and divisibility and deduces unbounded integral third coordinates at $5709$. [Exact Lean certificate](SymmetricPellThirdGeneral.lean)

The full conjecture requires all three coordinates to be integral at every admissible target. The Pell proof delivers an integral third coordinate on the stated families.

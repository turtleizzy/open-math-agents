# No integer point on one tangent plane at 114

There is no integer triple satisfying both equations
$$
x^3+y^3+z^3=114,\qquad
39075001x+16362025y+31651876z=2850.
$$
The Lean result establishes the tangent-plane parametrization and divisor bound. The exclusion below additionally uses a published height theorem and independent number-field and lattice computations outside Lean. The other planes on the surface remain available. [Lean parametrization](../TangentPlane114.lean)

## Reproduction

Run **python3 check.py** in this directory with Python, SymPy and PARI/GP installed. Set the environment variable **GP** to the executable path if needed. The replay used Python 3.13, SymPy 1.14 and PARI/GP 2.15.4, with one CPU, a 128 MB GP stack and a virtual memory limit of 2 GB.

The data file supplies field elements, exponent vectors and integer matrices. The verifier checks the associated identities. A class-group computation was used to discover the data. The replay only uses exact ideal arithmetic in a certified maximal order.

## From 1,152 divisors to three equations

Write the cubic and quadratic in the Lean criterion as $F,Q$ and the three coordinate directions as $L,M,N$. Every integer point gives a primitive pair $(u,v)$, an integer scale, and a nonzero $k=F(u,v)$ dividing the constant in that criterion. Changing the signs of both direction coordinates and the scale preserves the equations, so it suffices to test $k>0$.

For each prime power $m$, a primitive direction is a unit times $(r,1)$ or $(1,pr)$. Scaling multiplies $F$ by a cube and divides the tangent scale by the same unit. The first sieve imposes the cubic–quadratic scale equation and the coordinate congruences at 5. The moduli $64,81,49,19,25,125$ leave respectively $576,192,66,48,37,32$ divisors.

For each of two recorded linear forms $L_i$, the script checks polynomial identities expressing $u^3L_i$ and $v^3L_i$ as integer polynomial combinations of $F$ and $190Q$. Hence $k$ divides both $L_i$. A supplied two-column lattice basis $V,W$ and two dual rows $S,T$ express $(u,v)=sV+tW$ for integers $s,t$. The dual expressions use the four integers $u,v,L_1/k,L_2/k$. The identities reconstructing $u,v$ are checked coefficient by coefficient. In particular $(s,t)$ is primitive. The second sieve expands $F(sV+tW)$, cancels its common factor with $k$, and checks the congruences in both charts at $5,125,361,3125$. Three divisors remain.

- $705996226960211875$
- $101508573790485810625$
- $16166053301313707189375$

For each divisor the resulting primitive binary cubic $G$ satisfies $G(s,t)=95$. Its four coefficients are recomputed and matched against the field certificate.

## Unique ideal of norm 95

All three forms give the field $K$ defined by $X^3-X^2-75295786778452X+247180784041381863898$. GP checks irreducibility, obtains the maximal order, runs **nfcertify**, and checks the field discriminant $427313720696255702885308643932$. Each supplied nonrational element $\theta$ satisfies $G(\theta,1)=0$. Let $a=G(1,0)$ and $I=(1,\theta)$. GP verifies $N(I)=1/|a|$. A solution gives $\alpha=s-\theta t\in I$ with $|N(\alpha)|=95/|a|$. Thus $(\alpha)I^{-1}$ is integral of norm 95. The residue degrees over 5 are 1 and 2. There is a single prime over 19 of degree 1. Since 95 is squarefree, there is exactly one integral ideal $J$ of that norm.

For each form the certificate supplies a generator $\beta$ of $IJ$. It also supplies two units $\varepsilon_1,\varepsilon_2$ common to the three forms. Each is a product of small polynomial representatives to signed integer powers. GP factors the principal fractional ideal of every base, adds its valuations with the recorded exponents, and reconstructs the product ideal in Hermite normal form. The two unit identities and the three generator identities are verified exactly. Hence $\alpha/\beta$ is a unit.

## Index of the supplied unit subgroup

Use the first two logarithms $\log|\sigma_i(\varepsilon)|$ for a unit. The third equals the negative of their sum. The absolute determinant of the two supplied log vectors is checked to lie between $10^{13}$ and $10^{14}$, proving their independence.

Every nonzero point of the full log-unit lattice has sup norm greater than $0.1$ in these two coordinates. Otherwise all three logs would have absolute value at most $0.2$, giving $|\sigma_i(\varepsilon^2-1)|<1$ for all $i$, since $\exp(0.4)<2$. Their product would be a nonzero integer of absolute value below 1. A square of side $0.1$ therefore embeds, up to its boundary, in the quotient of the plane by the full lattice. The covolume of the full lattice is at least $0.01$. By Dirichlet’s unit theorem the index $e$ of the supplied lattice is a positive integer below $10^{16}$. This bound covers every possible saturation of the two units.

Write $u_{ij}=\log|\sigma_j(\varepsilon_i)|$. Multiplying $\beta$ by powers of these units reduces its first two logs in the supplied lattice. All three resulting logs $b_j=\log|\sigma_j(\beta)|$ are checked to have absolute value below $10^9$. For integers $m,n$, the putative solution satisfies
$$
e\log|\sigma_j(\alpha)|=m u_{1j}+n u_{2j}+e b_j.
$$
Absolute values absorb any torsion sign. All unit logs have absolute value below $10^8$.

## Bounding the solutions

Theorem 3, equation (3.3), of Bugeaud and Győry gives $\log H_0<c_4H^{2d-2}(\log H)^{2d-1}\log B$ for $H_0=\max(|s|,|t|)$ and $c_4=3^{3(d+9)}d^{18(d+1)}$. Taking $d=3$, coefficient bound $H=10^{21}$ and $B=95$ gives $\log H_0<10^{160}$. [Original paper, pp. 275–276](https://doi.org/10.4064/aa-74-3-273-292)

The conjugates $\theta_i$ all have absolute value below 100 and pairwise distances above $10^{-5}$. Thus $|\sigma_i(\alpha)|\le101H_0$, and the norm condition gives $|\sigma_i(\alpha)|>10^{-27}H_0^{-2}$. The inverse of the two-by-two unit-log matrix has entries of absolute value below $10^{-5}$ by the determinant bound. It follows that
$$
\max(|m|,|n|)<2\cdot10^{11}(10^9+100+2\log H_0)<10^{180}.
$$

For $t\ne0$, choose $i$ with $\theta_i$ closest to $s/t$, and use indices $j,k$ for the others. Then $|s/t-\theta_j|\ge|\theta_i-\theta_j|/2$, and likewise for $k$. Taking the product in the norm equation gives
$$
|s/t-\theta_i|\le 4\cdot95/(|a|10^{-10}|t|^3).
$$
For $|t|\ge10^{50}$, applying $|\log|1+x||\le2|x|$ whenever $|x|<1/2$ gives $|mA+nB+eC|<10^{35}/|t|^3$, where
$$
A=u_{1j}-u_{1k},\quad B=u_{2j}-u_{2k},\quad
C=b_j-b_k-\log|(\theta_i-\theta_j)/(\theta_i-\theta_k)|.
$$
The checker verifies $|A|>1$.

For a coefficient bound $b$ and integer $q$, approximate $qB/A$ and $qC/A$ by integers $v,w$ with absolute error below 2. The columns of
$$
\begin{pmatrix}1&0&0\\0&1&0\\v&w&q\end{pmatrix}
$$
generate a lattice containing $(n,e,nv+ew+mq)$. Since $e>0$ this vector is nonzero. If $q|(mA+nB+eC)/A|\le b$ and $|m|,|n|,e\le b$, its length would be less than $10b$. GP proposes a reduced basis. The verifier checks that its integer change of basis has determinant $\pm1$. The ratios of successive leading principal Gram determinants are the squared Gram–Schmidt lengths. Each exceeds $100b^2$. The highest nonzero coefficient of any lattice vector in that basis therefore gives length above $10b$, a contradiction.

For all nine root cases these checks pass first with $(q,b)=(10^{600},10^{180})$, giving $|t|<10^{220}$. Since $|a|>95$, the case $t=0$ is impossible. If $|s|>101|t|$, all three conjugates of $\alpha$ would have absolute value above 1, contradicting $|N\alpha|=95/|a|$. Hence $\log H_0<520$, improving the coefficient bound to $10^{25}$. Repeating with $(q,b)=(10^{100},10^{25})$ gives $|t|<10^{50}$.

The real computation uses closed fixed-point intervals on a $10^{-760}$ grid. Exact sign tests isolate roots. All interval operations round outwards. The logarithm uses Python Decimal’s correctly rounded **ln** at 860 significant digits, then widens each endpoint by three grid units. The determinant checks use exact integers.

## Finite enumeration

Each $a$ satisfies $8\cdot95\cdot10^{10}<|a|$. The closest-root estimate gives $|s/t-\theta_i|<1/(2t^2)$ for every nonzero $t$. Legendre’s continued fraction criterion applies since $s,t$ are coprime. For each of the nine real roots the checker enumerates convergents through denominator $10^{55}$ and tests **both signs** of 95. Both endpoints of the enclosing interval must supply the same partial quotients past that bound. No convergent passes.

An independent search using subdivision of the two primitive lattice cones through coordinate bound $10^{55}$ also returned an empty list for each form. The replay provides the continued fraction check.

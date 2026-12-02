# Split cusp directions and actual removal of a denominator three

Let F(x,y,z)=x³+y³+z³. Given an integer source P on F(P)=27n, consider the line P+tV with
$$
 V=(-54uv^2,\;u^3+153v^3,\;2u^3-180v^3),\qquad D=u^3-63v^3,\qquad F(V)=9D^3 .
$$
The last equality is the [cuspidal chart identity](TangentForwardExample.lean). Write A=ΣPᵢ²Vᵢ and B=ΣPᵢVᵢ². The two residual intersections are rational precisely when H=B²−12D³A is a rational square, with repeated roots allowed. Indeed their parameter equation is 9D³t²+3Bt+3A=0, and D never vanishes at a rational projective parameter. Scaling a source scales H by a square. A primitive integer parameter gives integral H, which is a square in Q precisely when it is an integer square.

## The generic fixed-source curve

The homogeneous H has degree twelve. At P=(1,−1,3), of level 27, its reduction modulo five has degree twelve and is coprime to its derivative. Thus the squarefree discriminant is a nonempty Zariski-open condition on the source. It is nonempty on every fixed nonzero surface over the algebraic closure, by scaling this source. The smooth projective double cover of the parameter line then has twelve branch points and genus five. The rational parameters at a given such rational source are finite by Faltings. No corresponding uniform height bound or enumeration is asserted. The three conjugate parameters D=0 have H=B² and give natural points over the cubic pole field. There is no rational parameter guaranteed for every rational source. [Finite-field checks](cusp_split_direction_check.py) · [Faltings, Satz 7](https://math.uchicago.edu/~drinfeld/Deligne%27s_conjecture_Manin_conf/Faltings_argument/Faltings.pdf#page=17)

At v=0 the radicand is −11P₂²+8P₂P₃−8P₃² up to a nonzero square, and is strictly negative except for P₂=P₃=0. At u=0 the primitive direction is (0,17,−20). A nonzero split intersection would give a rational chord in this direction with root difference t≠0. The midpoint coordinates U=2P₂+17t and W=2P₃−20t would satisfy 17U²−20W²=1029t². Reducing a primitive integer solution modulo 17 gives W²≡14t², whence 17 divides both W and t, then U too, impossible. If both residual roots coincide with the given source, the first polar gives 17P₂²=20P₃², again forcing P₂=P₃=0.

## Two local obstructions at the same source

For P=(3a,b,−b+9d) with b a three-adic unit, write H_P for the radicand. Exact integer polynomial expansions give
$$
 H_P(u,v)/27\equiv -b(b+d)u^{12}\pmod3,\qquad
 H_P(3s,v)/3^{11}\equiv-b(b+d)v^{12}\pmod3 .
$$
Thus if b+d is a unit, each primitive parameter has odd valuation 3 or 11, and the curve has no Q₃ point. At the other prime, the projective source residue (0:6:1) modulo 13 yields radicand residues 7,11,7,11,11,7,7,5,5,11,11,5,11,8 as u/v runs from 0 through 12 and infinity. Every entry is a nonzero nonsquare. Multiplying a projective source by any unit multiplies H by a square. These are obstructions at every primitive parameter. [Lean proof for both tests](CuspSplitDirections.lean)

For instance take P=(39j,−46,1), j≡−1 mod 3. Then n=(13j)³−3605≡3 mod 9. The listed order is obstructed at 13 and the swapped order is obstructed at 3 because d=−5 and b=1 in the swapped test. The other four permutations cannot lead to a point divisible by three. Indeed the primitive cusp direction has a unique zero coordinate modulo three, in its first position, whether u is a unit or 3 divides u (in the latter case divide the direction by its common power 9 before reducing). A line joining the primitive P to a triple divisible by three must reduce in precisely the direction of P. These selected sources span infinitely many cube classes. This also follows by the elementary squarefree polynomial argument below, since the cubic (13j)³−3605 has nonzero discriminant.

## Two integral endpoints in a single fixed direction

For V=(−9,10,−7), the primitive cusp direction at (3:1), let t run through multiples of 18 and put
$$
 G=810t^2-1,\quad h=14-800t,\quad s=32G,\qquad
 r=(55G+h,-40G+27th,47G).
$$
Write P=3r+sV and n=F(r). The exact identity 3ΣVᵢrᵢ²+sΣVᵢ²rᵢ−8s²=0 gives F(P)=27n. On the original level the third intersection of the line through r and P/3 is r+wV, where
$$
 w=(\sum V_i^2r_i-8s)/24=-3(3705t^2+750t+38)/2.
$$
Both endpoints r and r+wV are integral, they are distinct, and P/3 has exact denominator three. All these n are 3 modulo nine. At t=0 one gets n=−108744, P=(165,−200,83), r=(−41,40,−47), w=−57. To make P and r individually primitive throughout, one may further require t divisible by 2,3,5,47,53,83,227. Indeed the last coordinates are −83G and 47G. Apart from the listed primes, a common prime must kill both G and h, so divide 800²−810·14²=2³·5·53·227. At each listed prime the respective triple reduces to its primitive seed.

The sextic F(r) has degree six and squarefree reduction modulo seven. More generally every nonconstant squarefree integer polynomial f gives values in infinitely many rational cube classes on any fixed nonconstant integer progression. If the prime supports of the cube classes formed a finite set, enlarge that set by the discriminant, content and progression primes. Schur’s theorem gives another prime ℓ dividing a nonzero value on the progression. Its residue root is simple, and among lifts to mod ℓ² exactly one remains a root. Another lift yields valuation one, introducing ℓ into the cube class. Schur’s elementary assertion follows by taking any nonzero polynomial value c and evaluating at arguments a+cMk when all proposed prime divisors divide M. After division by c these values are 1 mod M and unbounded. The same proof applies to the extra primitivity progression. [Lean cube identities and denominator](CuspSplitSourceFamilies.lean) · [Squarefree-sextic check](cusp_split_direction_check.py)

## Changing direction repairs the very same obstructed sources

Use W=(3,−7,1), of cube sum −315, in place of the cusp. Set t=585k and
$$
 G=1-189t^2,\quad h=18-182t,\quad s=8G,\qquad
 r=(-13G+h,5G+9th,-10G),\qquad P=3r+sW .
$$
Again F(P)=27F(r), and n=F(r) is 6 modulo 9. The third point on the level n is r+wW with w=−12t(197t−25)/5, integral on this progression. For nonzero k the two integral endpoints are distinct and P/3 has exact denominator three. At k=0 the old source is (39,−41,−22), the target is −750 and r=(5,5,−10); the third point agrees with r only at this seed among the displayed integer parameters.

For every k, the original source reduces projectively to (0:6:1) modulo 13. Its swapped source has b+d nonzero modulo three by the above formula, so both aligned cusp orders are impossible at the same old point repaired by W. Requiring t also divisible by 2,7,11,251 ensures P is primitive. Its last coordinate is −22G. At any prime outside these and 3, a common divisor would divide G and h, hence 182²−189·18²=−2⁴·7·251. Primitivity at the fixed primes follows from the seed. The new sextic is squarefree of degree six modulo eleven, so this stronger assertion also holds in infinitely many cube classes. Negating all three points gives the opposite admissible residue class. The construction selects n through the sextic. It gives no result for an arbitrary prescribed n.

The two positive identities, both local obstructions at the repaired source, and their denominator-three and residue statements are [checked in Lean](CuspSplitSourceFamilies.lean). The generic genus, its use of Faltings, the full primitivity progressions and the infinitely-many-cube-classes argument are paper deductions. The finite-field gcds are checked by the linked exact script.

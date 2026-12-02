# A power gap at the lower edge of the affine chord chart

Fix an aligned integral source `P=(a,b,z)` with noncube target, as in the [fixed-pair-sum construction](prime_direction_affine_slices.md). Write `V=(u,3−u,3h)`, `H=max |Vᵢ|`, `q=F(V)/9>0`, `L=(a+b)/3`, `k=a−b`, and `α=Lk≠0`. If the integer discriminant is a square, then
```
q ≫_P H^(10/9).
```
When `z=0` this improves to `q ≫_P H^(3/2)`. Both inequalities allow composite q. The implied constants depend on the source. They allow individual successes below either power with a prescribed numerical constant.

## The small root and the auxiliary polynomial

It suffices to treat `q≤H^(10/9)`. For the stronger `z=0` assertion use `q≤H^(3/2)` instead. As H grows in either range, `|u|∼H` and `3h³∼−u²`, by `q=u²−3u+3+3h³`. In particular `H≍|h|^(3/2)`. Put
```
m=L u²−2bu+3b+3z h²,       B=αu+b²+z²h.
```
Then `|m|≍_P H²`, `|B|≍_P H`, and `B≡a² mod3`. The smaller in absolute value of the integer half-factors `(m±√Δ)/2` is a nonzero integer j with `j(m−j)=qB`. The larger has absolute value at least `|m|/2`, so `1≤|j|≪_P q/H`. Write `J=1+|j|`.

Use `v=h` and `x=B/α`. Then `u=x+s` with `s=s₀+s₁v=−(b²+z²v)/α`. Put
```
M(v)=L s²−2bs+3b+3zv²=cv²+dv+e₀,
T=α q−j(Lx+2Ls−2b),        e=e₀−j.
```
All the rational coefficients introduced below have denominators bounded in terms of P alone. Division of m by x gives
```
xT=j(cv²+dv+e).
```
Expansion of the defining cubic of q gives
```
x²+3v³=−Axv−Bx−C₂v²−C₁v−C₀+Y,
A=2s₁,        B=2s₀−3−jL/α,     C₂=s₁²,        Y=T/α,
C₁=s₁(2s₀−3)−2jLs₁/α,
C₀=s₀²−3s₀+3−j(2Ls₀−2b)/α.
```
Here the coefficient B in this display and below replaces the earlier polar named B. Set `D=6cd−c²C₂` and
```
Z=9T²+3c²j²v+3cAjT+Dj².
```
Multiplying by x² and using the two displayed equations cancels the terms in `v⁴,x²v,xv²,v³,x²`. The exact remainder is
```
x² Z = j² [ 9((d²+2ce)v²+2dev+e²)
          +3c(Ad−cB)xv+3cAe x−3c²C₁v²−3c²C₀v+3c²vY
          +D(−Axv−Bx−C₂v²−C₁v−C₀+Y) ].
```
The [ring identities](PrimeDirectionRungeAuxiliary.lean) are formalized over every commutative ring. The height argument below is a paper proof.

Assume `J≤H^(1/9)`, since otherwise `H<J⁹` already. We have `|x|≍H`, `|v|≪H^(2/3)`, and `|T|≪_P J H^(1/3)+J²/H ≪_P J H^(1/3)`. The coefficients `B,C₁,C₀,e` are `O_P(J)`. The fixed-denominator rational Z consequently satisfies `|Z|≪_P J³H^(−1/3)`. If it is nonzero its absolute value is bounded below by a source-dependent constant, which gives `H≪_P J⁹`.

If `c≠0` and `Z=0`, write `w=T/j`. Then
```
v=g(w)=−(9w²+3cAw+D)/(3c²),
xw=N(w,j)=c g(w)²+d g(w)+e₀−j.
```
For `w=0`, v is fixed and so is j, and hence H is bounded in the range under consideration. For nonzero w substitute `x=N/w, v=g(w), Y=jw/α` into the cubic:
```
N²+(Ag+B)Nw+(3g³+C₂g²+C₁g+C₀)w²−jw³/α=0.
```
This polynomial has degree at most eight in w, bounded coefficient denominators, and coefficient size `O_P(J²)`. Its constant term is nonzero except for the one fixed value `j=cg(0)²+dg(0)+e₀`. At that exceptional j the preceding [fixed-j finiteness proof](prime_direction_affine_slices.md#the-linear-height-end-is-finite-for-every-fixed-source) applies to the same quartic independently of the size of q. Indeed `c≠0` implies `z≠0`, for which the quartic is absolutely irreducible with two rational places at infinity. For every other j, the Cauchy root bound gives `|w|≪_P J²`, since the highest nonzero coefficient is bounded away from zero. Thus `|v|≪_P J⁴` and `H≪_P J⁶`.

If `c=0` but `d≠0`, then `|T|≪_P J H^(−1/3)+J²/H`. Its denominator is fixed, so for nonzero T this gives `H≪_P J³`. Otherwise `dv+e₀=j`, so `H≪_P J^(3/2)`. Finally, `d=2abz²/(Lk²)`, so `d=0` forces `z=0`; then `c=0` as well. Here `xT=j(e₀−j)`. A nonzero T gives `H≪_P J²`. If `T=0`, the unique fixed `j=e₀` reduces to the nonsingular Mordell equation in the linked fixed-j proof. Only finitely many solutions arise.

In all cases `H≪_P J⁹`, and for `z=0` one has `H≪_P J²`. Since `J≪_P q/H` this gives both asserted bounds. In the `z=0` case the proof uses the last equation directly and does not impose `J≤H^(1/9)`.

## A quantitative upper edge for prime directions

Suppose now q is prime and the target n is neither a cube nor twice a cube. A globally square discriminant supplies a nonzero integer root t of `qt²+mt+B=0`. This follows since q divides at least one integer half-factor of the discriminant, and the polar B is nonzero. Then `q|t|≪_P H²` and in particular `q≪_P H²`. The formula for q implies `|h|≪_P H^(2/3)`, so `|u|∼H` for growing H.

Write `f=F(P), (X,S−X,Z)=P+tV`, and `W=2X−S`. Then `S=a+b+3t` is nonzero, `|W|≍_P |t|H`, and the following equation has nonzero Mordell parameter:
```
[(6S)² W]² = (−12S Z)³ + K,        K=432S³(4f−S³).
```
Indeed, `S=0` forces the target to be a cube, and `S³=4f` makes it twice a cube. We have `|K|≪_P |t|⁶`. Stark's Theorem 1 gives `log H≪_{P,ε}|t|^(6+ε)` for every positive ε, after changing ε in the theorem. Consequently every globally split prime direction on this chart obeys
```
q ≪_{P,η} H² / (log(2H))^η               (0<η<1/6).
```
This is unconditional. [H. M. Stark, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2433.pdf#page=1) · [Exact Mordell identity](PrimeDirectionAffineSlices.lean)

Under the integer abc conjecture one also gets the power bound `q≪_{P,ε} H^(17/9+ε)`. Put `C=4f−S³≠0`. The original cube sum gives `3S W²+4Z³=C`. The case `Z=0` gives finitely many points because `S | f` and then W is fixed up to sign. For all remaining sufficiently large directions let `g=gcd(3S W²,4Z³)>0` and take the positive radical of the three primitive summands. It is bounded by `12|SWZ| |C|/g`: every prime of the first two summands divides `6SWZ` and the third summand is exactly `C/g`. Reordering signs permits the usual positive formulation of abc. Thus
```
|S W²| ≪_ε (|SWZC|)^(1+ε).
```
Here `|S|≍_P |t|`, `|Z|≪_P |t|H^(2/3)`, and `|C|≪_P |t|³`. Substitution gives `|t|³H²≪_{P,ε}(|t|⁶H^(5/3))^(1+ε)`, so `|t|≫_{P,ε}H^(1/9−ε)` after adjusting ε. The prime bound follows from `q|t|≪_P H²`. Only this last power upper bound uses abc. [Integer abc formulation](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf#page=2)

import PrimeCofactorTargets

/-! A binary cubic whose prime values give three pairwise coprime coordinates.
The two parameter directions separate the finitely many determinant primes. -/
namespace ThreeCubesResearch.PairwisePrimeCofactorCore

open PrimeDenominatorForms PrimeDenominatorClasses SumOfThreeCubes

def AtPrime (q : ℕ) (a b c : ℤ) : Prop :=
  (¬(q:ℤ)∣a ∨ ¬(q:ℤ)∣b) ∧ (¬(q:ℤ)∣a ∨ ¬(q:ℤ)∣c) ∧ (¬(q:ℤ)∣b ∨ ¬(q:ℤ)∣c)

def B (a b c : ℤ) := 27*a^2-18*b^2-24*c^2
def C (a b c : ℤ) := 342*(81*a+36*b+64*c)

theorem identity {a b c g : ℤ} (h : a^3+b^3+c^3=114*g) (u v : ℤ) :
    (a*u+1026*v)^3+(b*u-684*v)^3+(c*u-912*v)^3=
      114*form g (B a b c) (C a b c) 12996 u v := by
  unfold B C form
  linear_combination u^3*h

private theorem flex {x y z : ℤ} (h : x^3+y^3+z^3=0) :
    (x=0 ∧ y = -z) ∨ (y=0 ∧ x = -z) ∨ (z=0 ∧ x = -y) := by
  have rev {r s : ℤ} (h : r^3+s^3=0) : r = -s :=
    (Odd.pow_injective (by decide : Odd 3)) (by linear_combination h)
  by_cases hx : x=0
  · exact Or.inl ⟨hx,rev (by simpa [hx] using h)⟩
  by_cases hy : y=0
  · exact Or.inr (Or.inl ⟨hy,rev (by simpa [hy] using h)⟩)
  by_cases hz : z=0
  · exact Or.inr (Or.inr ⟨hz,rev (by simpa [hz] using h)⟩)
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree x y (-z) hx hy
    (neg_ne_zero.mpr hz) (by linear_combination h)).elim

private theorem no_root {a b c g : ℤ} (ha : 0<a) (hb : 0<b) (hc : 2*b<c)
    (h : a^3+b^3+c^3=114*g) {u v : ℤ} (hv : v≠0) :
    form g (B a b c) (C a b c) 12996 u v ≠ 0 := by
  intro bad
  let x := a*u+1026*v
  let y := b*u-684*v
  let z := c*u-912*v
  let d := 6*c-8*b
  let e := 9*c+8*a
  let f := -6*a-9*b
  have plane : d*x+e*y+f*z=0 := by dsimp [x,y,z,d,e,f];ring
  have neq1 : e-f≠0 := by dsimp [e,f];omega
  have neq2 : d-f≠0 := by dsimp [d,f];omega
  have neq3 : d-e≠0 := by dsimp [d,e];omega
  have cubes : x^3+y^3+z^3=0 := by rw [show x^3+y^3+z^3=_ from identity h u v,bad,mul_zero]
  have zeros : x=0 ∧ y=0 := by
    rcases flex cubes with ⟨x0,hy⟩|⟨y0,hx⟩|⟨z0,hx⟩
    · have ez : (e-f)*y=0 := by linear_combination plane-d*x0-f*hy
      exact ⟨x0,(mul_eq_zero.mp ez).resolve_left neq1⟩
    · have ez : (d-f)*x=0 := by linear_combination plane-e*y0-f*hx
      exact ⟨(mul_eq_zero.mp ez).resolve_left neq2,y0⟩
    · have ez : (d-e)*x=0 := by linear_combination plane-f*z0-e*hx
      have x0 := (mul_eq_zero.mp ez).resolve_left neq3
      exact ⟨x0,by omega⟩
  obtain ⟨x0,y0⟩ := zeros
  dsimp [x,y] at x0 y0
  have eq : (684*a+1026*b)*v=0 := by linear_combination b*x0-a*y0
  exact (mul_ne_zero (by positivity) hv) eq

private theorem sieve_multiplier {K : ℕ} (hK : K≠0) {D : ℤ} (hD : D≠0) :
    ∃ W : ℤ, W≠0 ∧ W≡1 [ZMOD (K:ℤ)] ∧
      ∀ q : ℕ, q.Prime → (q:ℤ)∣D → ¬q∣K → (q:ℤ)∣W := by
  let S := D.natAbs.primeFactors.filter (fun q => ¬q∣K)
  let P := ∏ q ∈ S, q
  have hp : 0<P := Finset.prod_pos fun q hq => (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hq).1).1.pos
  have cop : K.Coprime P := Nat.Coprime.prod_right fun q hq =>
    ((Nat.mem_primeFactors.1 (Finset.mem_filter.1 hq).1).1.coprime_iff_not_dvd.2
      (Finset.mem_filter.1 hq).2).symm
  obtain ⟨i,j,eq⟩ := (Int.isCoprime_iff_nat_coprime.2 (by simpa using cop) : IsCoprime (K:ℤ) (P:ℤ))
  let W := (j*P)^2+((K:ℤ)*P)^2
  have hp' : (0:ℤ)<P := by exact_mod_cast hp
  have hk' : (0:ℤ)<K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have wpos : 0<W := by dsimp [W]; positivity
  refine ⟨W,wpos.ne',Int.modEq_iff_dvd.2 ⟨i*(1+j*P)-(K:ℤ)*P^2,by dsimp [W];linear_combination -(1+j*P)*eq⟩,?_⟩
  intro q hq hd hk
  have mem : q∈S := Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2
    ⟨hq,Int.natCast_dvd.1 hd,Int.natAbs_ne_zero.2 hD⟩,hk⟩
  have qp : q∣P := Finset.dvd_prod_of_mem _ mem
  exact (Int.natCast_dvd_natCast.2 qp).trans ⟨(j^2+(K:ℤ)^2)*P,by dsimp [W];ring⟩

private theorem primitive {a b c d U V : ℤ} {p : ℕ} (hp : p.Prime)
    (h : form a b c d U V=p) {q : ℕ} (hq : q.Prime) : ¬((q:ℤ)∣U ∧ (q:ℤ)∣V) := by
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have sq : (q:ℤ)*(q:ℤ)∣(p:ℤ) :=
    ⟨q*form a b c d u v,by rw [←h,hu,hv];unfold form;ring⟩
  have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  exact (Int.prime_iff_natAbs_prime.2 (by simpa using hq) : Prime (q:ℤ)).not_isUnit
    (pi.squarefree q sq)

private theorem pair {a b t s U V W K : ℤ}
    (base : ∀ q : ℕ, q.Prime → (q:ℤ)∣K → ¬(q:ℤ)∣a ∨ ¬(q:ℤ)∣b)
    (unit : ∀ q : ℕ, q.Prime → (q:ℤ)∣t → (q:ℤ)∣K)
    (sel : ∀ q : ℕ, q.Prime → (q:ℤ)∣a*s-b*t → ¬(q:ℤ)∣K → (q:ℤ)∣W)
    (wu : W∣U) (kv : K∣V) (uv : ∀ q : ℕ, q.Prime → ¬((q:ℤ)∣U ∧ (q:ℤ)∣V)) :
    IsCoprime (a*U+t*V) (b*U+s*V) := by
  apply Int.isCoprime_iff_nat_coprime.2
  apply Nat.coprime_of_dvd
  intro q hq h1 h2
  have x := Int.natCast_dvd.2 h1
  have y := Int.natCast_dvd.2 h2
  have pr : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hq)
  by_cases hK : (q:ℤ)∣K
  · have hV := hK.trans kv
    have hU : ¬(q:ℤ)∣U := fun h => uv q hq ⟨h,hV⟩
    have aU : (q:ℤ)∣a*U := (dvd_add_left (dvd_mul_of_dvd_right hV t)).1 x
    have bU : (q:ℤ)∣b*U := (dvd_add_left (dvd_mul_of_dvd_right hV s)).1 y
    rcases base q hq hK with h|h
    · exact h ((pr.dvd_mul.1 aU).resolve_right hU)
    · exact h ((pr.dvd_mul.1 bU).resolve_right hU)
  · have tu : ¬(q:ℤ)∣t := fun h => hK (unit q hq h)
    have hU : ¬(q:ℤ)∣U := by
      intro us
      have tV : (q:ℤ)∣t*V := (dvd_add_right (dvd_mul_of_dvd_right us a)).1 x
      exact uv q hq ⟨us,(pr.dvd_mul.1 tV).resolve_left tu⟩
    have det : (q:ℤ)∣(a*s-b*t)*U := by
      obtain ⟨i,hi⟩ := x; obtain ⟨j,hj⟩ := y
      exact ⟨s*i-t*j,by linear_combination s*hi-t*hj⟩
    exact hU ((sel q hq ((pr.dvd_mul.1 det).resolve_right hU) hK).trans wu)

/-- Every integral seed satisfying the indicated local conditions gives
unbounded prime values with three pairwise coprime integer coordinates. -/
theorem from_seed (pv : TranslatedPrimeValues) {M : ℕ} (hM : M≠0) {a b c g : ℤ}
    (ha : 0<a) (hb : 0<b) (hc : 2*b<c) (h : a^3+b^3+c^3=114*g)
    (hg : IsCoprime ((114:ℤ)*M) g)
    (base : ∀ q : ℕ, q.Prime → q∣114*M → AtPrime q a b c) (L : ℕ) :
    ∃ (p : ℕ) (x y z : ℤ), p.Prime ∧ max 114 L<p ∧ (p:ZMod M)=g ∧
      x^3+y^3+z^3=114*p ∧ IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z := by
  let K : ℕ := 114*M
  have hK : K≠0 := mul_ne_zero (by decide) hM
  have kcast : (K:ℤ)≠0 := by exact_mod_cast hK
  have ndiv : (114:ℤ)∣K := ⟨M,by simp [K]⟩
  have mdiv : (M:ℤ)∣K := ⟨114,by simp [K,mul_comm]⟩
  have kg : IsCoprime (K:ℤ) g := by simpa [K] using hg
  let D1 := a*(-684)-b*1026
  let D2 := a*(-912)-c*1026
  let D3 := b*(-912)-c*(-684)
  have d1 : D1 ≠ 0 := by dsimp [D1];omega
  have d2 : D2 ≠ 0 := by dsimp [D2];omega
  have d3 : D3 ≠ 0 := by dsimp [D3];omega
  obtain ⟨W,hW,wcon,wdiv⟩ := sieve_multiplier hK (mul_ne_zero (mul_ne_zero d1 d2) d3)
  have kw : IsCoprime (K:ℤ) W :=
    CubicValueCRT.transfer_coprime (r:=1) (by exact ⟨0,1,by ring⟩) (Int.modEq_iff_dvd.1 wcon)
  have gne : g≠0 := by
    intro e
    have hpos : 0<c := by omega
    have pp : 0<a^3+b^3+c^3 := by positivity
    omega
  let A' := g*W^3
  let B' := B a b c*W^2*K
  let C' := C a b c*W*K^2
  let D' : ℤ := 12996*(K:ℤ)^3
  have ac : IsCoprime A' (K:ℤ) := kg.symm.mul_left kw.symm.pow_left
  have cop : IsCoprime A' D' :=
    (show IsCoprime A' ((114:ℤ)^2) from (ac.of_isCoprime_of_dvd_right ndiv).pow_right).mul_right ac.pow_right
  have an : A'≠0 := mul_ne_zero gne (pow_ne_zero 3 hW)
  have scale (u v : ℤ) : form A' B' C' D' u v =
      form g (B a b c) (C a b c) 12996 (W*u) ((K:ℤ)*v) := by dsimp [A',B',C',D',form];ring
  have ir : Irreducible (polynomial A' B' C' D') := by
    apply irred_of_nonzero an
    intro u v hv
    rw [scale]
    exact no_root ha hb hc h (mul_ne_zero kcast hv)
  have at10 : form A' B' C' D' 1 0=A' := by simp [form]
  obtain ⟨p,u,v,hp,bound,res,val⟩ := prime_at_residue pv an cop ir M hM 1 0
    (by rw [at10];exact (ac.of_isCoprime_of_dvd_right mdiv).symm) (max 114 L)
  let U := W*u
  let V := (K:ℤ)*v
  have eq : form g (B a b c) (C a b c) 12996 U V=p := (scale u v).symm.trans val
  have prog : (p:ZMod M)=g := by
    rw [at10] at res
    have rw1 := (ZMod.intCast_eq_intCast_iff W 1 M).2 (wcon.of_dvd mdiv)
    simpa [A',rw1] using res
  have base' (q : ℕ) (hq : q.Prime) (dv : (q:ℤ)∣K) := base q hq (Int.natCast_dvd_natCast.1 dv)
  have nonzero (t : ℤ) (td : t∣114^4) (q : ℕ) (hq : q.Prime) (qt : (q:ℤ)∣t) : (q:ℤ)∣K :=
    ((Int.prime_iff_natAbs_prime.2 (by simpa using hq) : Prime (q:ℤ)).dvd_of_dvd_pow (qt.trans td)).trans ndiv
  have cover (D : ℤ) (dv : D∣D1*D2*D3) (q : ℕ) (hq : q.Prime)
      (dq : (q:ℤ)∣D) (away : ¬(q:ℤ)∣K) : (q:ℤ)∣W :=
    wdiv q hq (dq.trans dv) (fun hh => away (Int.natCast_dvd_natCast.2 hh))
  have wU : W∣U := dvd_mul_right ..
  have kV : (K:ℤ)∣V := dvd_mul_right ..
  have prim (q : ℕ) (hq : q.Prime) := primitive hp eq hq
  refine ⟨p,a*U+1026*V,b*U+(-684)*V,c*U+(-912)*V,hp,bound,prog,?_,?_,?_,?_⟩
  · rw [←eq]
    convert identity h U V using 1;ring
  · exact pair (fun q hq hk => (base' q hq hk).1) (nonzero 1026 (by decide))
      (cover D1 (dvd_mul_of_dvd_left (dvd_mul_right ..) D3)) wU kV prim
  · exact pair (fun q hq hk => (base' q hq hk).2.1) (nonzero 1026 (by decide))
      (cover D2 (dvd_mul_of_dvd_left (dvd_mul_left ..) D3)) wU kV prim
  · exact pair (fun q hq hk => (base' q hq hk).2.2) (nonzero (-684) (by decide))
      (cover D3 (dvd_mul_left ..)) wU kV prim

#print axioms from_seed
end ThreeCubesResearch.PairwisePrimeCofactorCore

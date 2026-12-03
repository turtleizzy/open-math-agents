import TotalIsogenySelmerRatio
import Mathlib.NumberTheory.FLT.Three

/-! The three-division polynomial after quotienting by the boundary and the
arithmetic restrictions on consecutive rational three-isogenies. -/
namespace ThreeCubesResearch.TotalThreeIsogeny

theorem quotient_division (u k x : ℚ) :
    3*x^4 + u^2*x^3 - 27*k*u*x^2 + 3*(-4*u^3*k-27*k^2)*x - k*u^5-27*u^2*k^2 =
      (3*x+u^2)*(x^3-9*k*u*x-k*(u^3+27*k)) := by ring

theorem dual_abscissa {u k y : ℚ} (smooth : u^3 ≠ 27*k) :
    let x := -u^2/3
    y^2+u*x*y+k*y ≠ x^3-5*u*k*x-k*(u^3+7*k) := by
  dsimp
  intro e
  have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr smooth)
  have sq := sq_nonneg (2*y-u^3/3+k)
  nlinarith only [pos,sq,show 27*(2*y-u^3/3+k)^2+(u^3-27*k)^2=0 by linear_combination 108*e]

/-- The other abscissa is rational exactly on the cube locus of `k`. -/
theorem quotient_cube {u k x : ℚ} (smooth : u^3 ≠ 27*k)
    (eq : x^3-9*k*u*x-k*(u^3+27*k)=0) :
    ∃ h : ℚ, h^3=k ∧ x=u*h+3*h^2 := by
  let l := u^3-27*k
  let a := u^2*x+18*u*k-3*x^2
  have hl : l≠0 := sub_ne_zero.mpr smooth
  refine ⟨a/l,?_,?_⟩
  · field_simp
    dsimp [a,l]
    linear_combination (-729*k^2-108*k*u^3+243*k*u*x+u^6-9*u^4*x+27*u^2*x^2-27*x^3)*eq
  · field_simp
    dsimp [a,l]
    linear_combination (18*u^2-27*x)*eq

/-- Translation of the rational nondual flex and subtraction of its tangent. -/
theorem next_model (u h X Y : ℚ) :
    let k := h^3
    let x := X+h*(u+3*h)
    let y := Y+3*h*X+4*h^3
    (y^2+u*x*y+k*y)-(x^3-5*u*k*x-k*(u^3+7*k)) =
      (Y^2+(u+6*h)*X*Y+h*(u^2+3*u*h+9*h^2)*Y)-X^3 := by
  dsimp
  ring

/-- A single three-isogeny with rational torsion on both ends. -/
theorem levels (s h : ℚ) :
    (s+3*h)^3-3*(h*((2*s)^2+3*(2*s)*h+9*h^2))=s*(s^2-3*s*h+9*h^2) := by ring

private theorem common_two : ∀ i j : ZMod 2, j≠0 → i^3-3*j^3=0 →
    i^2-3*i*j+9*j^2≠0 := by decide

private theorem common_five : ∀ i j : ZMod 5, j≠0 → i^3-3*j^3=0 →
    i^2-3*i*j+9*j^2≠0 := by decide

/-- The roots of the two homogeneous level forms can meet at a prime other
than 3 only at an imprimitive pair. -/
theorem no_common_prime (p : ℕ) [Fact p.Prime] (other : p≠3) (a b : ZMod p)
    (primitive : a≠0 ∨ b≠0) (old : a^3-3*b^3=0) :
    a*(a^2-3*a*b+9*b^2)≠0 := by
  intro bad
  have b0 : b≠0 := by
    rintro rfl
    simp at old
    simp [old] at primitive
  rcases mul_eq_zero.mp bad with ha|hq
  · rw [ha] at old
    have eq3 : (3 : ZMod p)=0 := by
      have z : (3 : ZMod p)*b^3=0 := by linear_combination -old
      exact (mul_eq_zero.mp z).resolve_right (pow_ne_zero _ b0)
    have d : p∣3 := (ZMod.natCast_eq_zero_iff _ _).mp eq3
    exact other ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp d)
  · have h30 : (30 : ZMod p)*b^3=0 := by linear_combination (a+3*b)*hq-old
    have z := (mul_eq_zero.mp h30).resolve_right (pow_ne_zero _ b0)
    have d : p∣30 := (ZMod.natCast_eq_zero_iff _ _).mp z
    have bound := Nat.le_of_dvd (by decide : 0<30) d
    have small : p=2 ∨ p=5 := by
      have hp : Nat.Prime p := Fact.out
      interval_cases p <;> norm_num at *
    rcases small with rfl|rfl
    · exact common_two a b b0 old hq
    · exact common_five a b b0 old hq

/-- When three divides the first primitive input, its level has exactly one
factor of three. -/
theorem valuation_at_three (a b : ZMod 9) (ha : 3*a=0) (hb : 3*b≠0) :
    a^3-3*b^3=3 ∨ a^3-3*b^3=6 := by
  exact (by decide : ∀ i j : ZMod 9, 3*i=0 → 3*j≠0 → i^3-3*j^3=3 ∨ i^3-3*j^3=6) a b ha hb

private theorem nine_test : ∀ a b : ZMod 9, 3*a≠0 ∨ 3*b≠0 → a^3-3*b^3≠0 := by decide

/-- In lowest terms the two integral levels have gcd one or three. -/
theorem level_gcd (a b : ℤ) (cop : IsCoprime a b) :
    let A := a^3-3*b^3
    let B := a*(a^2-3*a*b+9*b^2)
    Int.gcd B A=1 ∨ Int.gcd B A=3 := by
  let A := a^3-3*b^3
  let B := a*(a^2-3*a*b+9*b^2)
  let g := Int.gcd B A
  change g=1 ∨ g=3
  obtain ⟨r,s,bez⟩ := cop
  have bezmod (m : ℕ) : (r:ZMod m)*a+s*b=1 := by
    norm_cast
    rw [bez]
    norm_num
  have ga : (g:ℤ)∣A := Int.gcd_dvd_right _ _
  have gb : (g:ℤ)∣B := Int.gcd_dvd_left _ _
  have prime {p : ℕ} (hp : p.Prime) (pd : p∣g) : p=3 := by
    by_contra other
    let _ : Fact p.Prime := ⟨hp⟩
    have divg : (p:ℤ)∣(g:ℤ) := by exact_mod_cast pd
    have eA := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr (dvd_trans divg ga)
    have eB := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr (dvd_trans divg gb)
    dsimp [A] at eA
    dsimp [B] at eB
    push_cast at eA eB
    apply no_common_prime p other (a:ZMod p) (b:ZMod p) _ eA eB
    by_contra! both
    simpa [both.1,both.2] using bezmod p
  have no9 : ¬9∣g := by
    intro h9
    have d : (9:ℤ)∣(g:ℤ) := by exact_mod_cast h9
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd A 9).mpr (dvd_trans d ga)
    dsimp [A] at z
    push_cast at z
    apply nine_test a b _ z
    by_contra! both
    have e : (3:ZMod 9)=r*(3*(a:ZMod 9))+s*(3*(b:ZMod 9)) := by
      linear_combination -3*(bezmod 9)
    rw [both.1,both.2] at e
    norm_num at e
    exact (by decide : (3:ZMod 9)≠0) e
  by_cases gone : g=1
  · exact Or.inl gone
  obtain ⟨p,hp,pg⟩ := Nat.exists_prime_and_dvd gone
  obtain rfl := prime hp pg
  obtain ⟨t,et⟩ := pg
  by_cases tone : t=1
  · exact Or.inr (by simpa [tone] using et)
  obtain ⟨q,hq,qt⟩ := Nat.exists_prime_and_dvd tone
  have eq := prime hq (dvd_trans qt (et ▸ dvd_mul_left t 3))
  subst q
  obtain ⟨j,hj⟩ := qt
  exact (no9 ⟨j,by rw [et,hj]; ring⟩).elim

/-- A cube ratio at a fixed target leaves only the classes of one and three. -/
theorem level_cube_class (a b : ℤ) (cop : IsCoprime a b) (v : ℚ)
    (bn : a*(a^2-3*a*b+9*b^2)≠0)
    (same : ((a^3-3*b^3:ℤ):ℚ) / ((a*(a^2-3*a*b+9*b^2):ℤ):ℚ) = v^3) :
    (∃ c : ℤ, a^3-3*b^3=c^3) ∨ (∃ c : ℤ, a^3-3*b^3=3*c^3) := by
  let A := a^3-3*b^3
  let B := a*(a^2-3*a*b+9*b^2)
  change (A:ℚ)/(B:ℚ)=v^3 at same
  change B≠0 at bn
  change (∃ c : ℤ, A=c^3) ∨ (∃ c : ℤ, A=3*c^3)
  rw [← Rat.divInt_eq_div] at same
  have num := congrArg Rat.num same
  rw [Rat.num_divInt,Rat.num_pow] at num
  have common := level_gcd a b cop
  change Int.gcd B A=1 ∨ Int.gcd B A=3 at common
  have divA : (Int.gcd B A : ℤ)∣B.sign*A := dvd_mul_of_dvd_right (Int.gcd_dvd_right B A) B.sign
  have mult := Int.ediv_mul_cancel divA
  rw [num] at mult
  have signs : B.sign=1 ∨ B.sign= -1 := by
    rcases lt_or_gt_of_ne bn with h|h
    · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
    · exact Or.inl (Int.sign_eq_one_of_pos h)
  rcases common with h|h <;> rw [h] at mult
  · left
    rcases signs with hs|hs
    · exact ⟨v.num,by simpa [hs] using mult.symm⟩
    · exact ⟨-v.num,by simp [hs] at mult; linear_combination mult⟩
  · right
    rcases signs with hs|hs
    · exact ⟨v.num,by simp [hs] at mult; linear_combination -mult⟩
    · exact ⟨-v.num,by simp [hs] at mult; linear_combination mult⟩

/-- A rational rescaling of a single quotient can return to the same
nonzero target only in the cube classes of one and three. -/
theorem single_level {s h v : ℚ} (hn : h≠0) (nonzero : s^3-3*h^3≠0)
    (eq : s^3-3*h^3=v^3*(s*(s^2-3*s*h+9*h^2))) :
    (∃ c : ℚ, s^3-3*h^3=c^3) ∨ (∃ c : ℚ, s^3-3*h^3=3*c^3) := by
  let r := s/h
  let a : ℤ := r.num
  let b : ℤ := r.den
  have cop : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
    exact r.reduced
  have bn : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast r.den_nz
  let t := h/(b:ℚ)
  have tn : t≠0 := div_ne_zero hn bn
  have ht : h=t*(b:ℚ) := by dsimp [t]; field_simp
  have rt : (a:ℚ)/(b:ℚ)=s/h := by simpa [a,b,r] using Rat.num_div_den r
  have st : s=t*(a:ℚ) := by dsimp [t]; field_simp at rt ⊢; linear_combination -rt
  let A := a^3-3*b^3
  let B := a*(a^2-3*a*b+9*b^2)
  have old : s^3-3*h^3=t^3*(A:ℚ) := by rw [st,ht]; dsimp [A]; push_cast; ring
  have neweq : s*(s^2-3*s*h+9*h^2)=t^3*(B:ℚ) := by
    rw [st,ht]; dsimp [B]; push_cast; ring
  have bq : (B:ℚ)≠0 := by intro bz; rw [neweq,bz,mul_zero,mul_zero] at eq; exact nonzero eq
  have bi : B≠0 := by exact_mod_cast bq
  have ratio : (A:ℚ)/(B:ℚ)=v^3 := by
    rw [old,neweq] at eq
    apply (div_eq_iff bq).mpr
    apply mul_left_cancel₀ (pow_ne_zero 3 tn)
    linear_combination eq
  rcases level_cube_class a b cop v bi ratio with ⟨c,hc⟩|⟨c,hc⟩
  · left; refine ⟨t*c,?_⟩; change A=c^3 at hc; rw [old,hc]; push_cast; ring
  · right; refine ⟨t*c,?_⟩; change A=3*c^3 at hc; rw [old,hc]; push_cast; ring

/-- A rational symmetric point on an integer total at an integer target
already gives an integral representation. -/
theorem symmetric_integral {s n : ℤ} {x : ℚ} (eq : 2*x^3+((s:ℚ)-2*x)^3=n) :
    ∃ a : ℤ, 2*a^3+(s-2*a)^3=n := by
  let a := x.num
  let b : ℤ := x.den
  have bn : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast x.den_nz
  have bx : x=(a:ℚ)/(b:ℚ) := by simpa [a,b] using (Rat.num_div_den x).symm
  rw [bx] at eq
  field_simp at eq
  have lev : 6*a*(s*b-a)^2=(s^3-n)*b^3 := by
    apply (Int.cast_inj (α:=ℚ)).mp
    push_cast
    linear_combination -eq
  have co : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
    exact x.reduced
  have cb : IsCoprime (s*b-a) b := by
    obtain ⟨r,t,bc⟩ := co
    exact ⟨-r,t+r*s,by linear_combination bc⟩
  have div : b^3 ∣ 6*(a*(s*b-a)^2) := ⟨s^3-n,by linear_combination lev⟩
  have small : b^3∣6 := (co.mul_left cb.pow_left).symm.pow_left.dvd_of_dvd_mul_right div
  have le := Int.le_of_dvd (by decide : 0<(6:ℤ)) small
  have bp : 0<b := by dsimp [b]; exact_mod_cast x.den_pos
  have one : b=1 := by
    by_contra bad
    have grow : (2:ℤ)^3≤b^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    omega
  refine ⟨a,?_⟩
  rw [one] at lev
  linear_combination -lev

/-- A second three-quotient carrying rational three-torsion forces one of
two ratios in the first plane. This uses the proven exponent-three FLT. -/
theorem consecutive_cube {z w : ℚ} (hw : w^3=z^2+3*z+9) : z=3 ∨ z= -6 := by
  by_contra! hz
  have wn : w≠0 := by intro h; rw [h] at hw; nlinarith [sq_nonneg (2*z+3)]
  have flt := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  apply flt (z+6) (3-z) (3*w) (by simpa [eq_neg_iff_add_eq_zero] using hz.2)
    (sub_ne_zero.mpr (Ne.symm hz.1)) (mul_ne_zero (by decide) wn)
  linear_combination -27*hw

theorem exceptional_chain (h : ℚ) :
    let u := -6*h
    let a := u+6*h
    let k := h*(u^2+3*u*h+9*h^2)
    a=0 ∧ k=(3*h)^3 ∧ (a/2)*( (a/2)^2-3*(a/2)*(3*h)+9*(3*h)^2 )=0 := by
  dsimp
  exact ⟨by ring,by ring,by ring⟩

end ThreeCubesResearch.TotalThreeIsogeny

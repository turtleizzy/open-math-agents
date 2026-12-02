import Mathlib

/-! Arbitrarily large rational primes splitting two prescribed quadratic
extensions, by an explicit quartic value with constant term one. -/
namespace ThreeCubesResearch.CubicGapExceptionalSplitAuxiliary

def quartic {K : Type*} [CommRing K] (a b T : K) := 1+T^2*((a-b)^2*T^2-2*(a+b))

theorem square_roots {K : Type*} [Field K] {a b T : K} (two : (2:K)≠0)
    (dn : a-b≠0) (tn : T≠0) (zero : quartic a b T=0) :
    IsSquare a ∧ IsSquare b := by
  let w := (a-b)*T
  have wn : w≠0 := mul_ne_zero dn tn
  have left : (w^2+a-b)^2=4*a*w^2 := by
    dsimp [w]; unfold quartic at zero; linear_combination (a-b)^2*zero
  have right : (w^2-a+b)^2=4*b*w^2 := by
    dsimp [w]; unfold quartic at zero; linear_combination (a-b)^2*zero
  constructor
  · refine ⟨(w^2+a-b)/(2*w),?_⟩; field_simp; linear_combination -left
  · refine ⟨(w^2-a+b)/(2*w),?_⟩; field_simp; linear_combination -right

theorem split_distinct (a b M : ℤ) (dn : a-b≠0) (mn : M≠0) :
    ∃ p : ℕ, p.Prime ∧ ¬(p:ℤ)∣M ∧
      IsSquare (a:ZMod p) ∧ IsSquare (b:ZMod p) ∧ (2:ZMod p)≠0 := by
  let E := |2*M*(a-b)|
  let w := 2*|a+b|+2
  let T := E*w
  have ep : 0<E := abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) mn) dn)
  have wp : 0<w := by dsimp [w]; positivity
  have tw : w≤T := by dsimp [T]; nlinarith [mul_le_mul_of_nonneg_right (show 1≤E by omega) wp.le]
  have tp : 0<T := wp.trans_le tw
  have dp : 1≤(a-b)^2 := by nlinarith [sq_pos_of_ne_zero dn]
  have inside : 0<(a-b)^2*T^2-2*(a+b) := by
    have z := mul_le_mul_of_nonneg_right dp (sq_nonneg T)
    dsimp [w] at tw
    nlinarith [le_abs_self (a+b),sq_nonneg (T-1)]
  let F := quartic a b T
  have fp : 1<F := by dsimp [F,quartic]; nlinarith [mul_pos (sq_pos_of_pos tp) inside]
  have absF : (F.natAbs:ℤ)=F := by rw [Int.natCast_natAbs,abs_of_pos]; omega
  have nn : F.natAbs≠1 := by omega
  let p := F.natAbs.minFac
  have pp : p.Prime := Nat.minFac_prime nn
  letI : Fact p.Prime := ⟨pp⟩
  have div : (p:ℤ)∣F := by rw [←absF]; exact_mod_cast Nat.minFac_dvd F.natAbs
  have zero : quartic (a:ZMod p) b T=0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd F p).mpr div
    simpa [F,quartic] using h
  have tz : (T:ZMod p)≠0 := by intro e; simp [quartic,e] at zero
  have eDiv : 2*M*(a-b)∣T := by
    apply dvd_trans ((dvd_abs ..).mpr (dvd_refl _))
    exact dvd_mul_right _ _
  have nnE : ((2*M*(a-b):ℤ):ZMod p)≠0 := by
    intro z
    exact tz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z).trans eDiv))
  push_cast at nnE
  have ⟨aa,bb⟩ := mul_ne_zero_iff.mp nnE
  obtain ⟨two,mm⟩ := mul_ne_zero_iff.mp aa
  obtain ⟨qa,qb⟩ := square_roots two bb tz zero
  exact ⟨p,pp,fun dv => mm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv),qa,qb,two⟩

theorem split (a b M : ℤ) (bn : b≠0) (mn : M≠0) :
    ∃ p : ℕ, p.Prime ∧ ¬(p:ℤ)∣M ∧ IsSquare (a:ZMod p) ∧ IsSquare (b:ZMod p) ∧ (2:ZMod p)≠0 := by
  by_cases same : a-b=0
  · obtain ⟨p,pp,avoid,a₂,_,two⟩ := split_distinct a (4*b) M (by omega) mn
    exact ⟨p,pp,avoid,a₂,(sub_eq_zero.mp same) ▸ a₂,two⟩
  · exact split_distinct a b M same mn

#print axioms split
#print axioms square_roots
end ThreeCubesResearch.CubicGapExceptionalSplitAuxiliary

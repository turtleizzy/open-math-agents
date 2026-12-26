import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! A short list of valuation tests for the quartic identities. -/
namespace ThreeCubesResearch.QuarticTrace
local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem val2 : v 2=0 := by
  have h : padicValNat 3 2=0 := padicValNat.eq_zero_of_not_dvd (by decide)
  simpa [h] using (padicValRat.of_nat (p:=3) (n:=2))

theorem val3 : v 3=1 := by simpa using (padicValRat.self (p:=3) (by decide))

theorem val4 : v 4=0 := by
  rw [show (4:ℚ)=2^2 by norm_num, padicValRat.pow, val2,mul_zero]

theorem val6 : v 6=1 := by
  rw [show (6:ℚ)=2*3 by norm_num,padicValRat.mul (by decide) (by decide),val2,val3,zero_add]

theorem val8 : v 8=0 := by
  rw [show (8:ℚ)=2^3 by norm_num,padicValRat.pow,val2,mul_zero]

theorem val9 : v 9=2 := by
  rw [show (9:ℚ)=3^2 by norm_num,padicValRat.pow,val3]
  decide

theorem val12 : v 12=1 := by
  rw [show (12:ℚ)=4*3 by norm_num,padicValRat.mul (by decide) (by decide),val4,val3,zero_add]

theorem val128 : v 128=0 := by
  rw [show (128:ℚ)=2^7 by norm_num,padicValRat.pow,val2,mul_zero]

theorem val288 : v 288=2 := by
  rw [show (288:ℚ)=2^5*9 by norm_num,padicValRat.mul (by decide) (by decide),
    padicValRat.pow,val2,val9,mul_zero,zero_add]

variable {k : ℤ}

theorem nz {u : ℚ} (hu : v u = -2+6*k) : u≠0 := by
  intro h
  rw [h,padicValRat.zero] at hu
  omega

theorem different {x y : ℚ} (hx : x≠0) (hy : y≠0) (hd : v x≠v y) :
    x+y≠0 ∧ v (x+y)=min (v x) (v y) := by
  have h : x+y≠0 := by
    intro e
    apply hd
    rw [eq_neg_of_add_eq_zero_left e, padicValRat.neg]
  exact ⟨h,padicValRat.add_eq_min h hx hy hd⟩

theorem avoid {x y : ℚ} (hx : x≠0) (hy : y≠0)
    (h : (-1+3*k ≤ v x ∧ -1+3*k ≤ v y) ∨ (v x ≤ -3+3*k ∧ v x < v y)) :
    v (x+y) ≠ -2+3*k := by
  intro hv
  have hn : x+y≠0 := by
    intro he
    rw [he,padicValRat.zero] at hv
    omega
  have m := padicValRat.min_le_padicValRat_add (p:=3) hn
  rcases h with h|h
  · omega
  have hd := (different hx hy h.2.ne).2
  omega

theorem noncube {m : ℚ} (hm : v m = -2+6*k) (h : ∃ w : ℚ, m=w^3) : False := by
  obtain ⟨w,rfl⟩ := h
  rw [padicValRat.pow] at hm
  omega

theorem nonsquare {m : ℚ} (hm : v m = -2+6*k) (h : ∃ w : ℚ, m=3*w^2) : False := by
  obtain ⟨w,rfl⟩ := h
  have hn := (mul_ne_zero_iff.mp (nz hm)).2
  rw [padicValRat.mul (by decide) hn,val3,padicValRat.pow] at hm
  omega

#print axioms avoid
end ThreeCubesResearch.QuarticTrace

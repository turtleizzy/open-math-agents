import Dec27StepBound

/-! Incidence weights for three shifted cubic characters. -/
namespace ThreeCubesResearch.CubicStep
open Polynomial
noncomputable section

abbrev Powers := Fin 3 × Fin 3 × Fin 3

variable {K : Type*} [Field K] [DecidableEq K]

def hit (x : K) : ℕ := if x≠1 then 1 else 0

theorem slice {u : K} (hu : u^3=1) (h : u≠1) (v : K) :
    2 ≤ ∑ i : Fin 3, hit (v*u^i.val) := by
  rw [Fin.sum_univ_three]
  change 2 ≤ hit (v*u^0)+hit (v*u^1)+hit (v*u^2)
  rw [pow_zero,mul_one,pow_one]
  by_cases hv : v=1
  · have hq : u^2≠1 := fun he => h (by rw [pow_succ,he,one_mul] at hu;exact hu)
    simp [hv,hit,h,hq]
  by_cases he : v*u=1
  · have hq : v*u^2≠1 := by rw [pow_two,←mul_assoc,he,one_mul];exact h
    simp [hit,hv,he,hq]
  · simp [hit,hv,he]

theorem slices {u v w : K} (hu : u^3=1) (hv : v^3=1) (hw : w^3=1)
    (h : ¬(u=1 ∧ v=1 ∧ w=1)) :
    18 ≤ ∑ i : Powers, hit (u^i.1.val*v^i.2.1.val*w^i.2.2.val) := by
  simp only [Fintype.sum_prod_type]
  by_cases c : w=1
  · rw [c]
    simp only [one_pow,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    by_cases b : v=1
    · have a : u≠1 := fun e => h ⟨e,b,c⟩
      rw [b]
      simp only [one_pow,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,←Finset.mul_sum]
      have g := slice hu a 1
      simp only [one_mul] at g
      omega
    · calc
        18 = ∑ _ : Fin 3, 3*2 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => by
          rw [←Finset.mul_sum]
          exact Nat.mul_le_mul_left 3 (slice hv b (u^i.val))
  · calc
      18 = ∑ _ : Fin 3, ∑ _ : Fin 3, 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        slice hw c (u^i.val*v^j.val)

#print axioms slices
end
end ThreeCubesResearch.CubicStep

import Mathlib

/-! A single system of compatible square roots of a negative integer at the denominator primes. -/
namespace ThreeCubesResearch.QuadLift

def disc (D : ℤ) := 1-D^2

theorem negative {D : ℤ} (d : 1< D.natAbs) : disc D<0 := by
  have v : 1 < |D| := by rw [Int.abs_eq_natAbs];exact_mod_cast d
  unfold disc
  nlinarith [sq_abs D]

variable {D : ℤ}

theorem lift (cop : IsCoprime D 2) :
    ∃ t : ℕ → ℤ, (∀ i, D∣t i-1) ∧ (∀ i, D^(i+1)∣t i^2-disc D) ∧
      ∀ i j, i≤ j → D^(i+1)∣t j-t i := by
  obtain ⟨v,u,h⟩ := cop
  let t : ℕ → ℤ := Nat.rec 1 (fun _ a => a-u*(a^2-disc D))
  have step (i : ℕ) : t (i+1)=t i-u*(t i^2-disc D) := rfl
  have strong (i : ℕ) : D∣t i-1 ∧ D^(i+1)∣t i^2-disc D := by
    induction i with
    | zero => exact ⟨by change D∣(1:ℤ)-1;simp,D,by change (1:ℤ)^2-disc D=D^1*D;unfold disc;ring⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih
      have r := (dvd_pow_self D (by omega : i+1≠0)).trans b
      rw [step]
      constructor
      · rw [sub_right_comm]
        exact dvd_sub a (dvd_mul_of_dvd_right r u)
      rw [pow_succ D (i+1),show (t i-u*(t i^2-disc D))^2-disc D =
        (t i^2-disc D)*(1-2*u*t i+u^2*(t i^2-disc D)) by ring]
      apply mul_dvd_mul b
      refine dvd_add ?_ (dvd_mul_of_dvd_right r _)
      rw [show 1-2*u*t i = v*D-2*u*(t i-1) by linear_combination -h]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right a _)
  refine ⟨t,fun i => (strong i).1,fun i => (strong i).2,?_⟩
  intro i j l
  induction j,l using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [step,sub_right_comm]
    exact dvd_sub ih (dvd_mul_of_dvd_right
      ((pow_dvd_pow D (Nat.add_le_add_right hj 1)).trans (strong j).2) _)

#print axioms negative
#print axioms lift

end ThreeCubesResearch.QuadLift

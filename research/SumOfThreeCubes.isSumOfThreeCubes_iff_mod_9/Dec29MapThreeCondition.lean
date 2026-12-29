import Dec29MapThreeTame
import Dec29MapThreeWeights

/-! Prime-to-three transfer criterion, given just the coefficient tests and residual identities. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]
noncomputable section
local notation "R" => Polynomial (K[X])

variable {A B V U W H : Polynomial (K[X])}

/-- The only two small-coefficient consequences needed from the
valuation calculation. The two exponents are reduced modulo three. -/
def Initial (B V : R) (a b : ℤ) : Prop :=
  (eval 0 (eval 0 B) ≠ 0 → ∃ n : ℤ,
    weight a b 0 0 0 0 n=0 ∨ weight a b 0 0 0 2 n=2) ∧
  ((eval 0 V).coeff 1 ≠ 0 → ∃ n : ℤ, weight a b 0 1 0 1 n=0)

theorem necessary {D m a b : ℤ}
    (ha : 0≤a ∧ a≤2) (hb : 0≤b ∧ b≤2)
    (hi : Initial B V a b) (h : Residue A B V)
    (hj : jac (X*A) V = C (C ((D*m:ℤ):K))*A^2) (hn : A≠0)
    (h0 : b=2 ∨ ¬3 ∣ D*m) :
    a=b ∧ (¬3 ∣ D*m) ∧ eval 0 (eval 0 A)=1 ∧ eval 0 (eval 0 B)=0 ∧
    (eval 0 V = eval 0 A * X ∨ eval 0 V = -(eval 0 A * X)) := by
  have cast : ((D*m:ℤ):K)≠0 ↔ ¬3 ∣ D*m :=
    not_congr (CharP.intCast_eq_zero_iff K 3 _)
  have hB : eval 0 (eval 0 B)=0 := by
    rcases h0 with rfl|hc
    · by_contra he
      obtain ⟨n,h|h⟩ := hi.1 he
      · have := zero_B a n
        omega
      · exact zero_DU a n h
    · exact (h.tame hj hn).mp (cast.mpr hc)
  have hc := (h.tame hj hn).mpr hB
  obtain ⟨h1,h2,hv⟩ := h.good (h.zero_axis hj hn hc)
  have hv' : (eval 0 V).coeff 1 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero] at h1
    rcases hv with e|e <;> rw [e] <;> simp [coeff_mul_X,h1]
  obtain ⟨n,he⟩ := hi.2 hv'
  exact ⟨unit_V ha hb he,cast.mp hc,h1,h2,hv⟩

#print axioms necessary
end

end ThreeCubesResearch.MapThree

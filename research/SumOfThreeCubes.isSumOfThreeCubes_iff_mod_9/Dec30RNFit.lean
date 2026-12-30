import Dec30RNExponent
import Dec30RNEscape
import Dec30RNRaise

/-! Simultaneous critical estimates at a single modulus. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

variable {C : ℝ} {Q₀ : ℕ}

def price (U : ℕ) (C : ℝ) := (32*(U:ℝ))^2*C

theorem price_high (u : 16 ≤ U) (cp : 0 < C) : C ≤ price U C := by
  have p : 1 ≤ 32*(U:ℝ) := by exact_mod_cast (show 1 ≤ 32*U by omega)
  exact le_mul_of_one_le_left cp.le (one_le_pow₀ p)

theorem tune_exponent (u : 16 ≤ U) (t : 1 < Q₀) (hq : 0 < q)
    (s : Q₀ ≤ q → Spot U q k) :
    ∃ β, Range q β ∧ (Q₀ ≤ q → (cutoff β q:ℤ) = (k:ℤ)^2 ∧
      (q:ℝ)^(2/3:ℝ) ≤ (32*U)*(q:ℝ)^β) := by
  by_cases e : Q₀ ≤ q
  · obtain ⟨β,r,f⟩ := exponent u (t.trans_le e) (s e)
    exact ⟨_,r,fun _ => f⟩
  exact ⟨0,extent le_rfl (by norm_num) hq,fun j => (e j).elim⟩

theorem fit_guard (u : 16 ≤ U) (t : 1 < Q₀) (s : Q₀ ≤ q → Spot U q k) (p : 0 < q)
    (z : c ≠ 0) (h : m ≠ 0) (cp : (Q₀:ℝ) ≤ C) (cost : Budget m c C) {X : Vec}
    (g : Aligned q c a b X) (i : (q:ℤ)^2 ∣ cube X-m) :
    ∃ v : Vec, sz v ≤ (q:ℤ)^2 ∧ (∀ j, v j ≡ X j [ZMOD (q:ℤ)]) ∧
      (q:ℤ)^2 ∣ cube v-m ∧ (¬ Guard (price U C) (2/3) q v → Q₀ ≤ q ∧ ¬ free q (32*k) a b) := by
  have pos : 0 < C := lt_of_lt_of_le (by exact_mod_cast (show 0 < Q₀ by omega)) cp
  obtain ⟨β,r,f⟩ := tune_exponent u t p s
  obtain ⟨v,y,j,l,o⟩ := compressed z p r.h r.p r.small r.enough g i
  refine ⟨v,l,y,j,fun ng => ?_⟩
  have q0 : Q₀ ≤ q := by
    by_contra! ql
    exact ng (guard_easy (extent (by norm_num) (by norm_num) p)
      (((Nat.cast_le.mpr ql.le).trans cp).trans (price_high u pos)) l)
  refine ⟨q0,fun fr => ?_⟩
  obtain ⟨eq,rp⟩ := f q0
  have w : Wide q a b (cutoff β q) := by
    rw [eq];exact widen u (s q0).kp p (s q0).lo (s q0).hi fr
  have gr := guard_good r z h cost w (g.pull y) (dvd_trans (dvd_pow_self _ (by decide)) j) (o w)
  exact ng (raise_guard gr pos (by exact_mod_cast (show 1 ≤ 32*U by omega)) rp)

#print axioms fit_guard

end
end ThreeCubesResearch.RN

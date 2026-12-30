import Dec30RNFit

/-! Using a variable cutoff across a compatible prefix of any length. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

variable {C : ℝ} {Q₀ : ℕ}

theorem fit_all (u : 16 ≤ U) (t : 1 < Q₀) {y : ℕ → ℕ}
    (s : ∀ q, Q₀ ≤ q → Spot U q (y q)) (hl : 0 < L)
    (z : c ≠ 0) (h : m ≠ 0) (cp : (Q₀:ℝ) ≤ C) (cost : Budget m c C) {X : Vec}
    (i : (L:ℤ)^2 ∣ cube X-m) (e : Aligned ((L:ℤ)^2) c a b X) :
    ∃ T, Prefix m L T ∧ (∀ q : ℕ, q ∣ L → ∀ j, T q j ≡ X j [ZMOD (q:ℤ)]) ∧
      ∀ q : ℕ, q ∣ L → ¬ Guard (price U C) (2/3) q (T q) →
      Q₀ ≤ q ∧ ¬ free q (32*y q) a b := by
  have pick (q : ℕ) : ∃ v : Vec, sz v ≤ (q:ℤ)^2 ∧ (q ∣ L →
      (∀ j, v j ≡ X j [ZMOD (q:ℤ)]) ∧ (q:ℤ)^2 ∣ cube v-m ∧
      (¬ Guard (price U C) (2/3) q v → Q₀ ≤ q ∧ ¬ free q (32*y q) a b)) := by
    by_cases d : q ∣ L
    · have p := Nat.pos_of_dvd_of_pos d hl
      have r : (q:ℤ) ∣ (L:ℤ) := Int.natCast_dvd_natCast.mpr d
      have f := dvd_trans r (dvd_pow_self (L:ℤ) (by decide : 2 ≠ 0))
      have g : Aligned q c a b X := ⟨e.1.of_dvd f,e.2.of_dvd f⟩
      obtain ⟨v,l,j⟩ := fit_guard u t (s q) p z h cp cost g
        (dvd_trans (pow_dvd_pow_of_dvd r 2) i)
      exact ⟨v,l,fun _ => j⟩
    exact ⟨0,by simp [sz],fun h' => (d h').elim⟩
  choose T f using pick
  refine ⟨T,⟨fun q => (f q).1,fun q d => ((f q).2 d).2.1,?_⟩,
    fun q d => ((f q).2 d).1,fun q d => ((f q).2 d).2.2⟩
  intro q r d v j
  exact (((f q).2 (dvd_trans v d)).1 j).trans ((((f r).2 d).1 j).symm.of_dvd
    (Int.natCast_dvd_natCast.mpr v))

#print axioms fit_all

end
end ThreeCubesResearch.RN

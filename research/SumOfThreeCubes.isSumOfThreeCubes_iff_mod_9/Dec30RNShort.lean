import Dec30RNTariff

/-! Any bounded number of moduli share one short row among the first logarithmically many. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {C : ℕ → ℝ} {T : ℕ → ℕ → Vec} {x : Vec}
variable {j i R k : ℕ} {S : Finset ℕ}

theorem first_hit (h : Series m C T) (p : 0 < j) (e : 0 < k)
    (n : S.card ≤ k) (u : ∀ q ∈ S, 0 < q ∧ q ≤ 2^j) :
    ∃ i < j, ∀ q ∈ S, Guard (tariff C (4*k)) (2/3) q (T i q) := by
  by_contra! t
  have l := miss_bound (R:=1) h p e n u
  rw [one_mul,mul_one] at l
  apply l.not_ge
  apply (card_range j).ge.trans
  apply card_le_card
  intro i w
  obtain ⟨q,y,r⟩ := t i (mem_range.mp w)
  exact mem_filter.mpr ⟨w,fun a => r (a q y)⟩

theorem height {E : ℝ} (h : Guard E (2/3) q x) (p : 0 < q) :
    (sz x:ℝ)^3 ≤ E^3*(q:ℝ)^4 := by
  have g := sz_nonneg x
  have w : (0:ℝ) ≤ sz x := by exact_mod_cast g
  have e := pow_le_pow_left₀ (by positivity) h.bound 3
  rw [mul_pow,two_thirds p,mul_pow] at e
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (q:ℝ)^2 by positivity)
  exact e.trans_eq (by ring)

structure ShortRows (m : ℤ) (T : ℕ → ℕ → Vec) : Prop where
  row : ∀ i, QC.Kit.Row m Set.univ (T i)
  hits : ∀ k : ℕ, 0 < k → ∃ E : ℝ, 0 < E ∧ ∀ j : ℕ, 0 < j → ∀ S : Finset ℕ,
    S.card ≤ k → (∀ q ∈ S, 0 < q ∧ q ≤ 2^j) →
    ∃ i < j, ∀ q ∈ S, (sz (T i q):ℝ)^3 ≤ E*(q:ℝ)^4

theorem short_rows_iff (m : ℤ) :
    (∃ T, ShortRows m T) ↔ ¬ (m ≡ 4 [ZMOD 9] ∨ m ≡ 5 [ZMOD 9]) := by
  constructor
  · rintro ⟨T,h⟩
    exact row_mod9 (h.row 0)
  intro a
  by_cases z : m = 0
  · subst m
    refine ⟨fun _ _ => 0,fun _ => ⟨?_,?_⟩,fun _ _ =>
      ⟨1,one_pos,fun j p S _ _ => ⟨0,p,fun q _ => ?_⟩⟩⟩
    · simp [cube]
    · exact fun _ _ _ _ _ => Int.ModEq.refl _
    simp [sz]
  obtain ⟨C,T,h⟩ := series ⟨z,a⟩
  refine ⟨T,h.row,fun k e =>
    ⟨(tariff C (4*k))^3,pow_pos (tariff_pos h.pos _) 3,fun j p S n u => ?_⟩⟩
  obtain ⟨i,w,f⟩ := first_hit h p e n u
  exact ⟨i,w,fun q d => height (f q d) (u q d).1⟩

#print axioms first_hit
#print axioms height
#print axioms short_rows_iff

end
end ThreeCubesResearch.RN

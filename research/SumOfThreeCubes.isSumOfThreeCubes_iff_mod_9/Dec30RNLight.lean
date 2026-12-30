import Dec30RNAlign
import Dec30RNTune

/-! A finite sample space with uniform control at each divisor. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

theorem light (h : m ≠ 0) (A : Anchor m) (H : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ L : ℕ, 0 < L → ∀ (w : (bundle A L).Plan)
      (X : (bundle A L).Sample (L^2) → Vec),
      (∀ x, (L:ℤ)^2 ∣ cube (X x)-m) →
      (∀ x, Aligned ((L:ℤ)^2) A.c (w.u x) (w.v x) (X x)) →
      ∃ T : (bundle A L).Sample (L^2) → ℕ → Vec,
        (∀ x, Prefix m L (T x)) ∧
        (∀ x q, q ∣ L → ∀ j, T x q j ≡ X x j [ZMOD (q:ℤ)]) ∧
        ∀ q, q ∣ L → H*(univ.filter (fun x => ¬ Guard E (2/3) q (T x q))).card ≤
          Fintype.card ((bundle A L).Sample (L^2)) := by
  obtain ⟨U,u,v⟩ := pay A H
  obtain ⟨N,n,p⟩ := choose_spot u
  choose! y s using p
  obtain ⟨C,cp,c⟩ := funds m A.c N
  have pos : 0 < C := lt_of_lt_of_le (by exact_mod_cast (show 0 < N by omega)) cp
  refine ⟨price U C,pos.trans_le (price_high u pos),fun L hl w X i e => ?_⟩
  choose T f g b using fun x => fit_all u n s hl A.nz h cp c (i x) (e x)
  refine ⟨T,f,g,fun q d => ?_⟩
  have q0 := Nat.pos_of_dvd_of_pos d hl
  by_cases j : N ≤ q
  · have z := sparse v w q0 (dvd_trans d (dvd_pow_self _ (by decide : 2 ≠ 0))) (s q j)
    apply le_trans _ z
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    by_contra e'
    exact (b x q d (mem_filter.mp hx).2).2 (avoids q0 e')
  have a : (univ.filter fun x => ¬ Guard (price U C) (2/3) q (T x q)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact j (b x q d (mem_filter.mp hx).2).1
  simp only [a,card_empty,mul_zero,zero_le]

#print axioms light

end
end ThreeCubesResearch.RN

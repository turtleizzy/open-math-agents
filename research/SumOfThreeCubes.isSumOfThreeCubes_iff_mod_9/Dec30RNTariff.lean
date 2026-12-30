import Dec30RNLimit

/-! A uniform exceptional fraction for simultaneous tests on arbitrary moduli. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {C : ℕ → ℝ} {T : ℕ → ℕ → Vec} {x : Vec}
variable {j i R k : ℕ} {S : Finset ℕ}

def tariff (C : ℕ → ℝ) (d : ℕ) := ∑ i ∈ range (d+1), C i

theorem tariff_pos (p : ∀ i, 0 < C i) (d : ℕ) : 0 < tariff C d :=
  (p 0).trans_le (single_le_sum (s:=range (d+1)) (f:=C)
    (fun i _ => (p i).le) (mem_range.mpr (Nat.succ_pos _)))

theorem relax {E F β : ℝ} (h : Guard E β q x) (w : E ≤ F) : Guard F β q x := by
  refine ⟨h.bound.trans (mul_le_mul_of_nonneg_right w (by positivity)),?_,?_,?_⟩
  · intro v n d
    exact (h.spread v n d).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right w (by positivity)) (by exact_mod_cast sz_nonneg v))
  · intro v n d
    exact (h.normal v n d).trans (mul_le_mul_of_nonneg_right w
      (by exact_mod_cast sz_nonneg v))
  obtain ⟨r,t,s⟩ := h.span
  exact ⟨r,t,s.trans (mul_le_mul_of_nonneg_right w (by positivity))⟩

theorem reprice (p : ∀ i, 0 < C i) (h : Guard (C i) (2/3) q x) (l : i ≤ k) :
    Guard (tariff C k) (2/3) q x := relax h (single_le_sum
      (s:=range (k+1)) (f:=C) (fun i _ => (p i).le) (mem_range.mpr (by omega)))

def missed (T : ℕ → ℕ → Vec) (E : ℝ) (S : Finset ℕ) (j : ℕ) :=
  (range j).filter (fun i => ¬ ∀ q ∈ S, Guard E (2/3) q (T i q))

theorem miss_bound (h : Series m C T) (p : 0 < j) (e : 0 < k)
    (n : S.card ≤ k) (u : ∀ q ∈ S, 0 < q ∧ q ≤ 2^j) :
    R * (missed T (tariff C (4*k*R)) S j).card < j := by
  by_cases f : S.Nonempty
  · choose! b l t using fun q (w : q ∈ S) => h.hit j p q (u q w).1 (u q w).2
    let Z := missed T (tariff C (4*k*R)) S j
    have z : Z ⊆ range j := filter_subset ..
    have big (i) (w : i ∈ Z) : 4*k*R ≤ ∑ q ∈ S, b q i := by
      by_contra! v
      apply (mem_filter.mp w).2
      intro q y
      exact reprice h.pos (l q y i (z w))
        ((single_le_sum (f:=fun q => b q i) (fun _ _ => Nat.zero_le _) y).trans v.le)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*k by omega)
    calc
      4*k*(R*Z.card) = ∑ _i ∈ Z, 4*k*R := by rw [sum_const,smul_eq_mul];ring
      _ ≤ ∑ i ∈ Z, ∑ q ∈ S, b q i := sum_le_sum big
      _ ≤ ∑ i ∈ range j, ∑ q ∈ S, b q i :=
        sum_le_sum_of_subset_of_nonneg z (fun _ _ _ => Nat.zero_le _)
      _ = ∑ q ∈ S, ∑ i ∈ range j, b q i := sum_comm
      _ < ∑ _q ∈ S, 4*j := sum_lt_sum_of_nonempty f t
      _ ≤ 4*k*j := by
        rw [sum_const,smul_eq_mul]
        exact (Nat.mul_le_mul_right (4*j) n).trans_eq (by ring)
  have : S = ∅ := not_nonempty_iff_eq_empty.mp f
  simpa [this,missed] using p

#print axioms miss_bound

end
end ThreeCubesResearch.RN

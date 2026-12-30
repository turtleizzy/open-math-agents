import Dec30RNMoment

/-! Moments for all initial segments of independent samples. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {Ω : Type} [Fintype Ω] {j N M : ℕ}

variable [Nonempty Ω]

def extend (f : Fin M → Ω) (i : ℕ) := if h : i < M then f ⟨i,h⟩ else Classical.arbitrary Ω

omit [Fintype Ω] in
theorem partial_sum (b : Ω → ℕ) (f : Fin M → Ω) (h : j ≤ M) :
    ∑ i ∈ range j, b (extend f i) =
      ∑ i : Fin M, if (i:ℕ) < j then b (f i) else 0 := by
  have e : (range M).filter (fun i => i < j) = range j := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [←e,sum_filter,←Fin.sum_univ_eq_sum_range]
  simp [extend]

theorem repeats (M : ℕ) {b : Ω → ℕ}
    (t : ∑ x, (2:ℝ)^(b x) ≤ 3*Fintype.card Ω) (h : j ≤ M) :
    ∑ f : Fin M → Ω, (2:ℝ)^(∑ i ∈ range j, b (extend f i)) ≤
      3^j * Fintype.card (Fin M → Ω) := by
  let P := fun (i : Fin M) (x : Ω) => (2:ℝ)^(if (i:ℕ) < j then b x else 0)
  have l (i : Fin M) : ∑ x, P i x ≤
      (3:ℝ)^(if (i:ℕ) < j then (1:ℕ) else 0)*Fintype.card Ω := by
    by_cases e : (i:ℕ) < j
    · simpa only [P,if_pos e,pow_one] using t
    simp [P,e]
  have c : (∑ i : Fin M, if (i:ℕ) < j then (1:ℕ) else 0) = j := by
    simpa only [sum_const,card_range,smul_eq_mul,mul_one] using
      (partial_sum (fun _ : Ω => 1) (fun _ => Classical.arbitrary Ω) h).symm
  calc
    _ = ∑ f : Fin M → Ω, ∏ i, P i (f i) := by
      apply sum_congr rfl
      intro f _
      rw [partial_sum b f h,←prod_pow_eq_pow_sum]
    _ = ∏ i, ∑ x, P i x := (Fintype.prod_sum P).symm
    _ ≤ _ := by
      apply (prod_le_prod (fun i (_ : i ∈ univ) =>
        sum_nonneg (s:=univ) (f:=P i) (fun x _ => by unfold P; positivity)) (fun i _ => l i)).trans
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,c,prod_const,card_univ,
        Fintype.card_fin,Fintype.card_pi_const,Nat.cast_pow]

#print axioms repeats

end
end ThreeCubesResearch.RN

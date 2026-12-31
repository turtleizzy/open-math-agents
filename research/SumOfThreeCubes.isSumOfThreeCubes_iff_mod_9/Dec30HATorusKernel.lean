import Dec30HATorusArc

/-! Expanding a product of powers of short geometric sums, with frequencies grouped by their coordinate sums. -/
namespace ThreeCubesResearch.HA.Torus

open Finset AddChar ZMod
open scoped Classical
set_option maxHeartbeats 1400000
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]
variable {B M H L K t m i j N d r a b : ℕ}

variable [NeZero B]

abbrev Draw (α : Type) (t N : ℕ) := α → Fin t → Fin N
abbrev Code (α : Type) (t N : ℕ) := α → Fin (t*N+1)

def code (u : Draw α t N) : Code α t N := fun i =>
  ⟨∑ j, (u i j).val,Nat.lt_succ_of_le (by
    simpa using sum_le_sum (s:=univ) (fun j _ => (u i j).isLt.le))⟩

def freq (a : α → ℤ) (v : α → Fin N) : ℤ := ∑ i,(v i).val*a i

theorem expanded (a : α → ℤ) (t N : ℕ) :
    ∑ u : Draw α t N,wave B (freq a (code u)) = ∏ i,(run B N (a i))^t := by
  have single (i : α) : ∑ v : Fin t → Fin N, wave B ((∑ j,(v j).val:ℕ)*(a i:ℤ)) =
      (run B N (a i))^t := by
    have h (v : Fin t → Fin N) :
        wave B ((∑ j,(v j).val:ℕ)*(a i:ℤ)) = ∏ j,wave B ((v j).val*a i) := by
      rw [Nat.cast_sum,sum_mul,wave_sum]
    simp_rw [h]
    rw [←Fintype.prod_sum (fun (_ : Fin t) (k : Fin N) => wave B (k.val*a i))]
    rw [prod_const,card_univ,Fintype.card_fin]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => wave B (j*a i)) N
  simp_rw [← single]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun u _ => wave_sum B _ _

theorem miss {a : ℤ} (h : (B:ℤ) < K*|rem B a|) : ‖run B (K^2) a‖ ≤ (K:ℝ) := by
  have y : (B:ℝ) < K*|(rem B a:ℝ)| := by exact_mod_cast h
  have r := (run_bound B (K^2) a).trans_lt y
  have bp : (0:ℝ) < B := by exact_mod_cast NeZero.pos B
  nlinarith only [r,y,bp,mul_nonneg (norm_nonneg (run B (K^2) a)) (abs_nonneg (rem B a:ℝ))]

theorem kernel_small (a : α → ℤ) (i : α) (h : (B:ℤ) < K*|rem B (a i)|) (t : ℕ) :
    (K:ℝ)^t * ‖∑ u : Draw α t (K^2),wave B (freq a (code u))‖ ≤
      Fintype.card (Draw α t (K^2)) := by
  rw [expanded,norm_prod]
  let f (j : α) := ‖run B (K^2) (a j)^t‖
  have l (j : α) : f j ≤ ((K:ℝ)^2)^t := by
    unfold f
    rw [norm_pow,←Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (run_le _ _ _) _
  have b : (K:ℝ)^t * f i ≤ ((K:ℝ)^2)^t := by
    unfold f
    rw [norm_pow,←mul_pow,sq (K:ℝ)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (miss h) (by positivity)) _
  change (K:ℝ)^t * (∏ j, f j) ≤ _
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_assoc]
  have v := Finset.prod_le_prod (s:=univ.erase i) (fun j _ => show 0 ≤ f j from norm_nonneg _)
    (fun j _ => l j)
  apply (mul_le_mul b v (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans
  rw [mul_prod_erase _ (fun _ => ((K:ℝ)^2)^t) (mem_univ i)]
  simp [Draw]

#print axioms expanded
#print axioms kernel_small

end
end ThreeCubesResearch.HA.Torus

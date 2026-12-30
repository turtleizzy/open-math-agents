import Dec30SieveFamily

/-! The classes retain at least half the unrestricted coprime density, up to the fixed progression factor. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

def defect (p : ℕ) := 1/((p:ℝ)-1)^2

theorem defect_nonneg (p : ℕ) : 0≤ defect p := by unfold defect;positivity

theorem defect_le (k : 5≤ p) : defect p ≤ 2*gap p := by
  have t : (5:ℝ)≤ p := by exact_mod_cast k
  have y : 0<(p:ℝ)-1 := by linarith
  have z : (0:ℝ)< p := by linarith
  rw [defect,gap]
  field_simp
  linarith

theorem loss_eq (h : p.Prime) : loss p=thin p * (1-defect p) := by
  have t : (1:ℝ)< p := by exact_mod_cast h.one_lt
  have y : 0<(p:ℝ)-1 := by linarith
  have z : (0:ℝ)< p := by linarith
  unfold loss thin defect
  field_simp
  ring

theorem defect_cost (a : Large L S) : ∑ p ∈ S, defect p ≤ 1/2 := by
  let b := S.sup id+5
  have k (p : ℕ) (i : p ∈ S) : 5≤ p := by have := (a p i).2;omega
  have sub : S ⊆ Ico 5 b := by
    intro p h
    have u : p≤ S.sup id := le_sup (f:=id) h
    exact mem_Ico.mpr ⟨k _ h,by unfold b;omega⟩
  apply (sum_le_sum (fun p h => defect_le (k p h))).trans
  rw [←Finset.mul_sum]
  have e := (sum_le_sum_of_subset_of_nonneg sub (f:=gap)
    (fun x h _ => gap_nonneg (by have := (mem_Ico.mp h).1;omega))).trans
      (gap_total 5 b (by decide) (by unfold b; omega))
  norm_num at e
  linarith

theorem remaining (a : Large L S) :
    1-(∑ p ∈ S, defect p) ≤ ∏ p ∈ S, (1-defect p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S i ih =>
    have u : Large L S := fun x h => a _ (mem_insert_of_mem h)
    have l := defect_cost a
    rw [sum_insert i] at l
    have v := sum_nonneg (s:=S) (fun x _ => defect_nonneg x)
    have b : 0≤1-defect p := by linarith
    rw [sum_insert i,prod_insert i]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih u) b)
    linarith only [mul_nonneg (defect_nonneg p) v]

theorem lower_loss (a : Large L S) : rho S/2 ≤ ∏ p ∈ S, loss p := by
  rw [prod_congr rfl (fun p i => loss_eq (a p i).1),prod_mul_distrib]
  have t : (1:ℝ)/2 ≤ ∏ p ∈ S, (1-defect p) := by
    linarith only [remaining a,defect_cost a]
  have w : 0≤ rho S := prod_nonneg fun p i => (thin_pos (a p i).1).le
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left t w

#print axioms lower_loss

end

end ThreeCubesResearch.Sieve

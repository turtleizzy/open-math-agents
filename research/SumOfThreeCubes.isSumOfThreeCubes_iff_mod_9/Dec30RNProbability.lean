import Dec30RNFees

/-! A cubic upper bound on the fraction of samples with a short tangent vector. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

variable {X Y : ℕ}

theorem slab_scale (w : K.Plan) (hq : 0 < q) (dl : q ∣ L) (gq : g ∣ q) (gx : g ≤ X)
    (e : scale q X) :
    ((slab w L (q/g) (X/g)).card:ℝ)*q ≤
      (A.B:ℝ)^4 * Fintype.card (K.Sample L) * (3*(X:ℝ))^3 * (fee q g / (g:ℝ)^2) := by
  have gp := Nat.pos_of_dvd_of_pos gq hq
  have j := Nat.div_pos (Nat.le_of_dvd hq gq) gp
  have h := Nat.div_dvd_of_dvd gq
  let U : ℝ := (A.B:ℝ)^4 * Fintype.card (K.Sample L)
  have m := (slab_bound j (dvd_trans h dl) w (X/g)).trans
    (mul_le_mul_of_nonneg_left (mean_bound K j h hq e gp (-(↑(X/g):ℤ)) rfl)
      (show 0 ≤ U by unfold U; positivity))
  calc
    _ = ((slab w L (q/g) (X/g)).card:ℝ)*↑(q/g)*g := by
      rw [mul_assoc,←Nat.cast_mul (q/g) g,Nat.div_mul_cancel gq]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right m (Nat.cast_nonneg g)).trans
      have f := mul_le_mul_of_nonneg_left (volume gp gx)
        (mul_nonneg (show 0 ≤ U by unfold U; positivity) (fee_pos q g).le)
      unfold U at *
      simp only [div_eq_mul_inv] at f ⊢
      linarith only [f]

def total (A : Anchor m) := (A.B:ℝ)^4 * 27 * limit

theorem total_pos (A : Anchor m) : 0 < total A := by
  have := A.pos
  have := limit_pos
  unfold total
  positivity

theorem union_cost (w : K.Plan) (hq : 0 < q) (ql : q ∣ L) (e : scale q X) :
    ((events w L q X).card:ℝ)*q ≤ total A * Fintype.card (K.Sample L) * (X:ℝ)^3 := by
  let S := q.divisors.filter (· ≤ X)
  have h : ((events w L q X).card:ℝ) ≤
      ∑ g ∈ S, ((slab w L (q/g) (X/g)).card:ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
  rw [sum_mul]
  apply (sum_le_sum fun g (hg : g ∈ S) => slab_scale w hq ql
    (Nat.mem_divisors.mp (mem_filter.mp hg).1).1 (mem_filter.mp hg).2 e).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (fees hq (s:=S) (filter_subset _ _)) (by positivity)).trans_eq
  unfold total
  ring

#print axioms total_pos
#print axioms union_cost

end
end ThreeCubesResearch.RN

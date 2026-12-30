import Dec30LadderRows

/-! The determinant of the translated matrix contains a quadratic power of the modulus. -/
namespace ThreeCubesResearch.Ladder

open Matrix Finset

variable {t : ℕ} {B r s : ℤ}

def weight (t : ℕ) : Index t → ℕ
  | .inl i => i
  | .inr i => i.val+1

theorem sum_weight (t : ℕ) : ∑ i, weight t i = t*(t+1) := by
  have h := sum_range_id_mul_two (t+1)
  rw [Nat.add_sub_cancel,sum_range_succ] at h
  rw [Fintype.sum_sum_type]
  simp only [weight]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Fin.sum_univ_eq_sum_range (fun i => i+1),
    sum_range_succ,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,mul_comm t (t+1)]
  omega

structure Along (B r s : ℤ) (d : Sample) : Prop where
  fst : B∣d.y-r*d.x
  snd : B∣d.k-d.g*(s*d.x)

theorem weight_div {d : Sample} (h : Along B r s d) (i : Index t) :
    B^(weight t i)∣row t (off r s d) i := by
  cases i with
  | inl j => exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h.fst j.val) _
  | inr j =>
    rw [weight,pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_left h.snd _) (pow_dvd_pow_of_dvd h.fst j.val)

theorem det_dvd (d : Index t → Sample) (h : ∀ i, Along B r s (d i)) :
    B^(t*(t+1))∣(of (fun i => row t (d i))).det := by
  rw [translate_rows r s,Matrix.det_mul]
  apply dvd_mul_of_dvd_left
  rw [Matrix.det_apply',←sum_weight,←prod_pow_eq_pow_sum]
  apply dvd_sum
  intro σ _
  exact dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _ (fun i _ => weight_div (h (σ i)) i)) _

#print axioms det_dvd

end ThreeCubesResearch.Ladder

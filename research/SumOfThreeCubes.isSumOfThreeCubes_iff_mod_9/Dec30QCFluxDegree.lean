import Dec30QCFluxOrder

/-! Degree bounds for the determinant in the full and short denominator cases. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m : ℚ} {P Q : Poly} {d h j : ℕ}

theorem degree_D (l m : ℚ) : (D l m).natDegree ≤ 6 := by
  unfold D discr
  compute_degree!

theorem degree_U (l m : ℚ) : (U l m).natDegree ≤ 5 := by
  unfold U con0
  compute_degree!

theorem degree_V (l m : ℚ) : (V l m).natDegree ≤ 5 := by
  unfold V con1
  compute_degree!

theorem degree_W (l m : ℚ) : (W l m).natDegree ≤ 2 := by
  unfold W con2
  compute_degree!

theorem degree_B (l m : ℚ) : (B l m).natDegree ≤ 5 := by
  unfold B coeff0
  compute_degree!

private theorem deg_der_mul {b : ℕ} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ b)
    (_hd : 0 < d+b) :
    (derivative P*Q).natDegree ≤ d+b-1 := by
  by_cases e : P.natDegree=0
  · have hz : derivative P=0 := by
      by_contra hn
      exact derivative_ne_zero.mp hn e
    simp [hz]
  apply le_trans natDegree_mul_le
  rw [natDegree_derivative]
  omega

theorem degree_det_aux {b : ℕ} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ b)
    (hd : 0 < d) (hb : b ≤ d) (hd' : d ≤ b+1) :
    (det l m P Q).natDegree ≤ d+b+5 := by
  have h1 := deg_der_mul hp hq (by omega)
  have h2 := deg_der_mul hq hp (by omega)
  rw [mul_comm (derivative Q)] at h2
  have hx := natDegree_sub_le (derivative P * Q) (P * derivative Q)
  have hy := natDegree_mul_le (p:=D l m) (q:=derivative P*Q-P*derivative Q)
  have hu := natDegree_mul_le (p:=U l m) (q:=Q^2)
  have hv := natDegree_mul_le (p:=V l m) (q:=P)
  have hv' := natDegree_mul_le (p:=V l m*P) (q:=Q)
  have hw := natDegree_mul_le (p:=W l m) (q:=P^2)
  rw [natDegree_pow] at hu hw
  have := degree_D l m
  have := degree_U l m
  have := degree_V l m
  have := degree_W l m
  unfold det
  apply le_trans (natDegree_sub_le _ _); apply max_le
  · apply le_trans (natDegree_sub_le _ _); apply max_le
    · apply le_trans (natDegree_sub_le _ _); apply max_le <;> omega
    · omega
  · omega

theorem degree_det (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hd : 0 < d) : (det l m P Q).natDegree ≤ 2*d+5 := by
  simpa [two_mul] using degree_det_aux (l:=l) (m:=m) hp hq hd (le_refl _) (by omega)

theorem degree_short (hp : P.natDegree ≤ d) (hq : Q.natDegree < d) :
    (det l m P Q).natDegree ≤ 2*d+4 := by
  have := degree_det_aux (l:=l) (m:=m) (b:=d-1) hp (by omega : Q.natDegree ≤ d-1)
    (by omega) (by omega) (by omega)
  omega

theorem order_bound (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hd : 0 < d) (hp0 : P.eval 0=0) (hq0 : Q.eval 0≠0)
    (he : X^(h+1) ∣ E l m P Q) :
    h+1 ≤ 2*d+6 ∧ (Q.natDegree < d → h+1 ≤ 2*d+5) := by
  have b := natDegree_le_of_dvd (det_dvd hp0 hq0 he) (det_ne hp0 hq0)
  rw [natDegree_X_pow] at b
  have := degree_det (l:=l) (m:=m) hp hq hd
  refine ⟨by omega, fun sq => ?_⟩
  have := degree_short (l:=l) (m:=m) hp sq
  omega

#print axioms degree_det
#print axioms degree_short
#print axioms order_bound

end
end Flux

end ThreeCubesResearch.QC

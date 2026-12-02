import HBMTranslatedAngularTail

/-! Uniform truncation and product localization of the triangular
angular weight, with the full dependence on the width and cutoff. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedAngularTruncation
open Finset AddCircle HBMTranslatedAngularWindow HBMTranslatedTriangularPhase HBMTranslatedAngularTail
open scoped Classical

def modes (M : ℕ) : Finset ℤ := Icc (-(M:ℤ)) (M:ℤ)
def shift (δ a : ℝ) (j : ℤ) : ℂ := fourier j (a:AddCircle (1:ℝ))*(weight δ j:ℂ)
def approx (δ a : ℝ) (M : ℕ) : ℂ := ∑ j∈modes M,shift δ a j

theorem absolute {δ : ℝ} (dp : 0<δ) (a : ℝ) (j : ℤ) : ‖shift δ a j‖=weight δ j := by
  have w : 0≤weight δ j := by dsimp [weight];positivity
  rw [shift,norm_mul,fourier_apply,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg w]

theorem approx_norm {δ : ℝ} (dp : 0<δ) (d1 : δ≤1) (a : ℝ) (M : ℕ) : ‖approx δ a M‖≤1 := by
  apply (norm_sum_le _ _).trans
  simp_rw [absolute dp]
  rw [←(mass dp d1).tsum_eq]
  apply (mass dp d1).summable.sum_le_tsum
  intro j _;dsimp [weight];positivity

theorem uniform {δ : ℝ} (dp : 0<δ) (half : δ≤1/2) {M : ℕ} (mp : 0<M) (a : ℝ) :
    ‖(tent δ a:ℂ)-approx δ a M‖≤2/(δ*Real.pi^2*M) := by
  have ext := expansion dp half a
  change HasSum (shift δ a) (tent δ a:ℂ) at ext
  have support (j : ℤ) (out : j∉modes M) : M<j.natAbs := by
    by_contra! small;apply out
    apply mem_Icc.2
    rcases Int.natAbs_eq_iff.1 (rfl : j.natAbs=j.natAbs) with h|h <;> omega
  have wt := (mass dp (by linarith)).summable.subtype (fun i => i∉modes M)
  have bd : (∑' j : {i : ℤ // i∉modes M},weight δ j)≤2/(δ*Real.pi^2*M) := by
    apply wt.tsum_le_of_sum_le
    intro U
    let v := Function.Embedding.subtype (fun i : ℤ => i∉modes M)
    have h := finite_tail dp (by linarith) mp (U.map v) (fun j hj => by
      obtain ⟨k,_,rfl⟩ := mem_map.1 hj;exact support k k.property)
    simpa only [sum_map,Function.Embedding.subtype_apply,v,Function.comp_apply] using h
  rw [←ext.tsum_eq,←ext.summable.sum_add_tsum_subtype_compl (modes M)]
  change ‖(approx δ a M+_)-approx δ a M‖≤_
  rw [add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (wt.congr (fun j => (absolute dp a j).symm))).trans
  simpa only [absolute dp] using bd

theorem tent_norm {δ : ℝ} (dp : 0<δ) (half : δ≤1/2) (a : ℝ) : ‖(tent δ a:ℂ)‖≤1 := by
  have h := expansion dp half a
  change HasSum (shift δ a) (tent δ a:ℂ) at h
  rw [←h.tsum_eq]
  apply (norm_tsum_le_tsum_norm (by simpa only [absolute dp] using (mass dp (by linarith)).summable)).trans
  simp_rw [absolute dp,(mass dp (by linarith)).tsum_eq]
  rfl

theorem product {δ : ℝ} (dp : 0<δ) (half : δ≤1/2) {M : ℕ} (mp : 0<M) (a b : ℝ) :
    ‖(tent δ a:ℂ)*(tent δ b:ℂ)-approx δ a M*approx δ b M‖≤4/(δ*Real.pi^2*M) := by
  let A : ℂ := tent δ a
  let B : ℂ := tent δ b
  let C := approx δ a M
  let D := approx δ b M
  let R := 2/(δ*Real.pi^2*M)
  change ‖A*B-C*D‖≤_
  rw [show A*B-C*D=(A-C)*B+C*(B-D) by ring]
  calc
    _ ≤ ‖(A-C)*B‖+‖C*(B-D)‖ := norm_add_le _ _
    _ ≤ R*1+1*R := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul (uniform dp half mp a) (tent_norm dp half b) (norm_nonneg _) (by dsimp [R];positivity))
        (mul_le_mul (approx_norm dp (by linarith) a M) (uniform dp half mp b) (norm_nonneg _) zero_le_one)
    _ = _ := by dsimp [R];ring

#print axioms uniform
#print axioms product
end ThreeCubesResearch.HBMTranslatedAngularTruncation

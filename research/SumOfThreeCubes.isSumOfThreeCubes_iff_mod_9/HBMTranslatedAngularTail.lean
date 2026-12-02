import HBMTranslatedTriangularPhase

/-! Uniform removal of the high angular frequencies of the periodic
triangle. Each Fourier coefficient is nonnegative, and all frequencies
beyond M cost at most 2/(δ π² M), for any location of the window. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedAngularTail
open Finset Complex AddCircle HBMTranslatedAngularWindow HBMTranslatedTriangularPhase
open scoped Classical
theorem point {δ : ℝ} (dp : 0<δ) (d1 : δ≤1) {j : ℤ} (jn : j≠0) :
    weight δ j ≤ (1/(δ*Real.pi^2))/(j.natAbs:ℝ)^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (coeff_decay (le_refl 0) dp.le d1 jn) 2
  have r : |(j:ℝ)|=(j.natAbs:ℝ) := by
    cases j with
    | ofNat n => simp
    | negSucc n => simp only [Int.cast_negSucc,Int.natAbs_negSucc,Nat.cast_succ];rw [abs_of_nonpos (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])];ring
  rw [r] at h
  unfold weight
  calc
    _ ≤ (1/(Real.pi*(j.natAbs:ℝ)))^2/δ := div_le_div_of_nonneg_right h dp.le
    _ = _ := by ring

theorem finite_tail {δ : ℝ} (dp : 0<δ) (d1 : δ≤1) {M : ℕ} (mp : 0<M) (U : Finset ℤ)
    (tail : ∀ j∈U,M<j.natAbs) :
    (∑ j∈U,weight δ j)≤2/(δ*Real.pi^2*M) := by
  let B := U.sup Int.natAbs
  let index (j : ℤ) := j.natAbs-(M+1)
  let C := 1/(δ*Real.pi^2)
  have cn : 0≤C := by dsimp [C];positivity
  have into (j) (hj : j∈U) : index j∈range B := by
    have h : j.natAbs≤B := le_sup (f:=Int.natAbs) hj
    have l := tail j hj
    simp only [index,mem_range];omega
  let a (i : ℕ) : ℝ := 1/((M:ℝ)+i)
  have step (i : ℕ) : 1/((M:ℝ)+i+1)^2≤a i-a (i+1) := by
    have pos : 0<(M:ℝ)+i := by positivity
    dsimp [a];push_cast
    rw [←add_assoc]
    field_simp
    nlinarith [sq_nonneg ((M:ℝ)+i)]
  have fiber (i : ℕ) : (∑ j∈U.filter (fun j => index j=i),weight δ j) ≤ 2*C*(a i-a (i+1)) := by
    let V := U.filter (fun j => index j=i)
    have size (j : ℤ) (hj : j∈V) : j.natAbs=M+i+1 := by
      obtain ⟨inU,eq⟩ := mem_filter.1 hj;have lb := tail j inU;dsimp only [index] at eq;omega
    have card : V.card≤2 := by
      apply (card_le_card (t:={((M+i+1:ℕ):ℤ),-((M+i+1:ℕ):ℤ)}) _).trans card_le_two
      intro j hj
      have eq := size j hj
      simp only [mem_insert,mem_singleton]
      exact Int.natAbs_eq_iff.1 eq
    calc
      (∑ j∈V,weight δ j) ≤ ∑ _j∈V,C*(1/((M:ℝ)+i+1)^2) := by
        apply sum_le_sum;intro j hj
        have nz : j≠0 := by intro z;have lb := size j hj;simp [z] at lb
        calc
          _ ≤ C/(j.natAbs:ℝ)^2 := point dp d1 nz
          _ = _ := by rw [size _ hj];push_cast;ring
      _ ≤ 2*C*(1/((M:ℝ)+i+1)^2) := by
        simp only [sum_const,nsmul_eq_mul]
        rw [mul_assoc]
        gcongr;exact_mod_cast card
      _ ≤ _ := mul_le_mul_of_nonneg_left (step i) (by positivity)
  rw [←sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ i∈range B,2*C*(a i-a (i+1)) := sum_le_sum fun i _ => fiber i
    _ = 2*C*(a 0-a B) := by rw [←Finset.mul_sum,sum_range_sub']
    _ ≤ 2*C*a 0 := by
      have ab : 0≤a B := by dsimp [a];positivity
      exact mul_le_mul_of_nonneg_left (sub_le_self _ ab) (by positivity)
    _ = _ := by dsimp [C,a];ring

#print axioms point
#print axioms finite_tail
end ThreeCubesResearch.HBMTranslatedAngularTail

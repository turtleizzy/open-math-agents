import HBMTranslatedAngularTruncation

/-! Turning short-interval prime-ideal character estimates into a
two-angle tent-weighted estimate. There is just one possible main
frequency, with its exact coefficient δ²; the error from the bounded
low frequencies does not grow with their number. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAngular
open Finset AddCircle HBMTranslatedAngularWindow HBMTranslatedTriangularPhase HBMTranslatedAngularTruncation
open scoped Classical

theorem zero_weight {δ : ℝ} (dp : 0<δ) (d1 : δ≤1) : weight δ 0=δ := by
  have eq := coeff_formula (le_refl 0) dp.le d1 0
  simp only [neg_zero,fourier_zero,intervalIntegral.integral_const,sub_zero] at eq
  rw [weight,eq];simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg dp.le,field]

theorem bounded_mass {δ : ℝ} (dp : 0<δ) (d1 : δ≤1) (M : ℕ) : (∑ j∈modes M,weight δ j)≤1 := by
  rw [←(mass dp d1).tsum_eq]
  apply (mass dp d1).summable.sum_le_tsum
  intro i _;dsimp [weight];positivity

variable {ι : Type*}
def coefficient (U : Finset ι) (w : ι→ℂ) (a b : ι→ℝ) (j k : ℤ) : ℂ :=
  ∑ i∈U,w i*fourier j (a i:AddCircle (1:ℝ))*fourier k (b i:AddCircle (1:ℝ))

theorem exchange (U : Finset ι) (w : ι→ℂ) (a b : ι→ℝ) (δ : ℝ) (M : ℕ) :
    (∑ i∈U,w i*approx δ (a i) M*approx δ (b i) M)=
    ∑ j∈modes M,∑ k∈modes M,(weight δ j:ℂ)*weight δ k*coefficient U w a b j k := by
  simp only [coefficient,approx,shift,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro j _
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro k _
  apply sum_congr rfl;intro i _;ring

theorem localized (U : Finset ι) (w : ι→ℂ) (a b : ι→ℝ) {δ E : ℝ} (dp : 0<δ) (half : δ≤1/2)
    {M : ℕ} (mp : 0<M) (main : ℂ) (en : 0≤E)
    (low : ∀ j∈modes M,∀ k∈modes M,‖coefficient U w a b j k-(if j=0 ∧ k=0 then main else 0)‖≤E) :
    ‖(∑ i∈U,w i*(tent δ (a i):ℂ)*(tent δ (b i):ℂ))-(δ:ℂ)^2*main‖≤
      E+4/(δ*Real.pi^2*M)*(∑ i∈U,‖w i‖) := by
  let F (j k : ℤ) := (weight δ j:ℂ)*weight δ k
  let B (j k : ℤ) := if j=0 ∧ k=0 then main else 0
  let S := ∑ i∈U,w i*approx δ (a i) M*approx δ (b i) M
  have m0 : (0:ℤ)∈modes M := mem_Icc.2 ⟨by exact_mod_cast (show -(M:ℤ)≤0 by omega),by positivity⟩
  have f0 : (∑ j∈modes M,∑ k∈modes M,F j k*B j k)=(δ:ℂ)^2*main := by
    simp [F,B,ite_and,m0,zero_weight dp (by linarith),pow_two]
  have wn (j : ℤ) : 0≤weight δ j := by dsimp [weight];positivity
  have small : ‖S-(δ:ℂ)^2*main‖≤E := by
    rw [←f0,show S=∑ j∈modes M,∑ k∈modes M,F j k*coefficient U w a b j k from exchange ..,
      ←sum_sub_distrib]
    simp_rw [←sum_sub_distrib,←mul_sub]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j∈modes M,∑ k∈modes M,weight δ j*weight δ k*E := by
        apply sum_le_sum;intro j hj;apply (norm_sum_le _ _).trans
        apply sum_le_sum;intro k hk
        simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wn _)]
        exact mul_le_mul_of_nonneg_left (low j hj k hk) (mul_nonneg (wn _) (wn _))
      _ = (∑ j∈modes M,weight δ j)*(∑ k∈modes M,weight δ k)*E := by simp only [sum_mul,mul_sum,mul_assoc,mul_left_comm]
      _ ≤ E := by
        have bd := bounded_mass dp (by linarith) M
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul bd bd (sum_nonneg (fun j _ => wn j)) zero_le_one) en
  have tail : ‖(∑ i∈U,w i*(tent δ (a i):ℂ)*(tent δ (b i):ℂ))-S‖≤4/(δ*Real.pi^2*M)*(∑ i∈U,‖w i‖) := by
    dsimp only [S];rw [←sum_sub_distrib,mul_sum]
    apply (norm_sum_le _ _).trans;apply sum_le_sum;intro i _
    rw [mul_assoc,mul_assoc,←mul_sub,norm_mul,mul_comm _ ‖w i‖]
    exact mul_le_mul_of_nonneg_left (product dp half mp (a i) (b i)) (norm_nonneg _)
  have tri := dist_triangle (∑ i∈U,w i*(tent δ (a i):ℂ)*(tent δ (b i):ℂ)) S ((δ:ℂ)^2*main)
  simp only [dist_eq_norm] at tri
  linarith

#print axioms localized
end ThreeCubesResearch.HBMTranslatedHeckeAngular

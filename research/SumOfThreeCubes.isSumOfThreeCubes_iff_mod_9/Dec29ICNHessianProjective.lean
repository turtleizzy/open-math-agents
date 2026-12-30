import Dec29ICNHessianField
import Dec29ICNHessianVolume
import Dec29ICNHessianNormalized

/-! From an integral zero of a product to projective rationality of its three factors. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix

set_option maxHeartbeats 1500000
noncomputable section

def lift (v : V ℤ) : V ℝ := fun i => (v i:ℝ)

@[simp] private theorem lift_add (v w : V ℤ) : lift (v+w)=lift v+lift w := by
  ext i
  simp [lift]
@[simp] private theorem lift_sub (v w : V ℤ) : lift (v-w)=lift v-lift w := by
  ext i
  simp [lift]
@[simp] private theorem lift_e (i : I) : lift (e i)=Pi.single i 1 := by
  ext j
  simp [lift,e,Pi.single_apply]

private theorem cross_image (A : M ℝ) (ha : ∀ i, A i 0 = 1) (v w : V ℤ) :
    cross (A *ᵥ lift v) (A *ᵥ lift w) =
    A.det * (lift v 1 * lift w 2 - lift v 2 * lift w 1) := by
  simp only [cross,Matrix.mulVec,vec3_dotProduct,det_fin_three,ha]
  ring

private theorem cross_nonzero (A : M ℝ) (ha : ∀ i, A i 0 = 1)
    (hd : A.det ≠ 0) (v : V ℤ) (hv : v ≠ 0) (hz : prod3 (A *ᵥ lift v) = 0) :
    ∃ w : V ℤ, cross (A *ᵥ lift v) (A *ᵥ lift w) ≠ 0 := by
  by_cases h₁ : v 1 = 0
  · have h₂ : v 2 ≠ 0 := by
      intro h₂
      have h₀ : v 0 = 0 := by
        simp only [prod3,Matrix.mulVec,vec3_dotProduct,lift,ha,h₁,h₂] at hz
        simpa using hz
      apply hv
      ext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    refine ⟨e 1,?_⟩
    rw [cross_image A ha]
    simp [lift,e,h₂,hd]
  refine ⟨e 2,?_⟩
  rw [cross_image A ha]
  simp [lift,e,h₁,hd]

theorem matrix_rational (K : Subfield ℝ) (A : M ℝ) (ha : ∀ i, A i 0 = 1)
    (hd : A.det ∈ K) (hd' : A.det ≠ 0) (v : V ℤ) (hv : v ≠ 0)
    (hz : prod3 (A *ᵥ lift v) = 0) (hp : ∀ u, prod3 (A *ᵥ lift u) ∈ K) :
    ∀ i j, A i j ∈ K := by
  obtain ⟨w,hw⟩ := cross_nonzero A ha hd' v hv hz
  have h₀ : A *ᵥ lift (e 0) = 1 := by
    rw [lift_e,Matrix.mulVec_single_one]
    exact funext ha
  have ht (u : V ℤ) :
      tr3 (A *ᵥ lift u) ∈ K ∧ pair3 (A *ᵥ lift u) ∈ K := by
    apply polar_tr _ _ (hp u)
    · simpa only [lift_add,Matrix.mulVec_add,h₀] using hp (e 0+u)
    · simpa only [lift_sub,Matrix.mulVec_sub,h₀] using hp (e 0-u)
  have hq (u : V ℤ) : sq3 (A *ᵥ lift u) ∈ K := polar_sq (ht u).1 (ht u).2
  have hb (u : V ℤ) : (A *ᵥ lift v) ⬝ᵥ (A *ᵥ lift u) ∈ K :=
    polar_dot (hq v) (hq u) (by simpa only [lift_add,Matrix.mulVec_add] using hq (v+u))
  have hc (u : V ℤ) : cross (A *ᵥ lift v) (A *ᵥ lift u) ∈ K := by
    rw [cross_image A ha]
    exact K.mul_mem hd (K.sub_mem
      (K.mul_mem (K.intCast_mem (v 1)) (K.intCast_mem (u 2)))
      (K.mul_mem (K.intCast_mem (v 2)) (K.intCast_mem (u 1))))
  have hg : dprod (A *ᵥ lift v) (A *ᵥ lift w) ∈ K := by
    apply polar_deriv _ _ (hp w)
    · simpa only [lift_add,Matrix.mulVec_add] using hp (v+w)
    · simpa only [lift_sub,Matrix.mulVec_sub] using hp (v-w)
  have hξ := recover_alt hz (ht v).1 (ht v).2 (hq v) (ht w).1 (hb w) hg (hc w) hw
  have hm := recover_zero hz (ht v).1 (ht v).2 hξ
  intro i j
  have h := recover_all (width_ne hw) hm (ht v).1 (hq v) (ht (e j)).1 (hb (e j)) (hc (e j)) i
  simpa [Matrix.col_apply] using h

def rowNormalize (L : M ℝ) : M ℝ := Matrix.of fun i j => L i j / L i 0

theorem norm_det (L : M ℝ) :
    (rowNormalize L).det = L.det / prod3 (L.col 0) := by
  simp only [rowNormalize,det_fin_three,Matrix.of_apply,prod3,Matrix.col_apply,div_eq_mul_inv,
    _root_.mul_inv_rev]
  ring

theorem norm_prod (L : M ℝ) (v : V ℝ) :
    prod3 (rowNormalize L *ᵥ v) = prod3 (L *ᵥ v) / prod3 (L.col 0) := by
  simp only [rowNormalize,Matrix.mulVec,vec3_dotProduct,Matrix.of_apply,prod3,Matrix.col_apply,
    div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem rational_rows (L : M ℝ) (hd : |L.det|=1)
    (ht : prod3 (L.col 0) ≠ 0) (hp : ∀ v : V ℤ, ∃ m : ℤ, prod3 (L *ᵥ lift v) = m) :
    ∃ A : M ℚ, ∀ i j, (A i j : ℝ) = L i j / L i 0 := by
  obtain ⟨v,hv,hs⟩ := small_product L hd
  obtain ⟨m,hm⟩ := hp v
  change |prod3 (L *ᵥ lift v)| < 1 at hs
  rw [hm,← Int.cast_abs,← Int.cast_one,Int.cast_lt,Int.abs_lt_one_iff] at hs
  have hz : prod3 (rowNormalize L *ᵥ lift v)=0 := by
    rw [norm_prod,hm,hs,Int.cast_zero,zero_div]
  let K := (algebraMap ℚ ℝ).fieldRange
  have hk (u : V ℤ) : prod3 (L *ᵥ lift u) ∈ K := by
    obtain ⟨a,h⟩ := hp u
    rw [h]
    exact K.intCast_mem _
  have hc : prod3 (L.col 0) ∈ K := by simpa using hk (e 0)
  have he : L.det = 1 ∨ L.det = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd
  have hf : L.det ∈ K := by
    rcases he with h|h <;> rw [h] <;> simp
  have hd₀ : L.det ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  have hq : (rowNormalize L).det ∈ K := by rw [norm_det]; exact K.div_mem hf hc
  have hr : (rowNormalize L).det ≠ 0 := by rw [norm_det]; exact div_ne_zero hd₀ ht
  have hu : ∀ i, rowNormalize L i 0=1 := by
    simp only [prod3,ne_eq,mul_eq_zero,Matrix.col_apply,not_or] at ht
    intro i
    change L i 0 / L i 0 = 1
    apply div_self
    fin_cases i
    · exact ht.1.1
    · exact ht.1.2
    · exact ht.2
  have h := matrix_rational K _ hu hq hr v hv hz (fun u => by
    rw [norm_prod]; exact K.div_mem (hk u) hc)
  have ha (i j : I) : ∃ a : ℚ, (a:ℝ)=L i j/L i 0 := by
    obtain ⟨a,ha⟩ := h i j
    exact ⟨a,ha⟩
  choose f hf using ha
  exact ⟨Matrix.of f,hf⟩

#print axioms matrix_rational
#print axioms norm_det
#print axioms norm_prod
#print axioms rational_rows
end
end ThreeCubesResearch.ICN.Hessian

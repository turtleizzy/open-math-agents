import Dec29ICNHessianMatrix

/-! A small product of three unimodular real linear forms. -/
namespace ThreeCubesResearch.ICN.Hessian
open Matrix MeasureTheory Module

set_option maxHeartbeats 1500000

private theorem short_box (L : M ℝ) (h : |L.det|=8/9) :
    ∃ v : V ℤ, v ≠ 0 ∧ ∀ i, |(L *ᵥ (fun j => (v j:ℝ))) i| < 1 := by
  let b := Pi.basisFun ℝ I
  let U : Set (V ℝ) := Set.pi Set.univ fun _ => Set.Ioo (-1:ℝ) 1
  let F := ZSpan.fundamentalDomain b
  let f := Matrix.toLin' L
  have hd : |LinearMap.det f|=8/9 := by simpa [f,LinearMap.det_toLin'] using h
  have h₀ : LinearMap.det f ≠ 0 := by intro he; rw [he] at hd; norm_num at hd
  have hb : volume F = 1 := by
    unfold F b
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
    simp
  have hu : volume U=8 := by
    unfold U
    rw [volume_pi,Measure.pi_pi,Fin.prod_univ_three]
    norm_num
  have hm : volume F * 2 ^ finrank ℝ (V ℝ) < volume (f ⁻¹' U) := by
    rw [hb,Module.finrank_pi,Measure.addHaar_preimage_linearMap volume h₀,hu,abs_inv,hd]
    norm_num [I]
    exact (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp (by norm_num)
  have hc : Convex ℝ U := convex_pi fun _ _ => convex_Ioo _ _
  have hs : ∀ x ∈ f ⁻¹' U, -x ∈ f ⁻¹' U := by
    intro x hx
    change f x ∈ U at hx
    change f (-x) ∈ U
    rw [map_neg]
    intro i hi
    have hi' : -1 < f x i ∧ f x i < 1 := hx i hi
    change -1 < -(f x i) ∧ -(f x i) < 1
    constructor <;> linarith
  have hfund := ZSpan.isAddFundamentalDomain b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨x,hx,hmem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := (Submodule.span ℤ (Set.range b)).toAddSubgroup) hfund hs (hc.linear_preimage f) hm
  have hx' : ∀ i, ∃ z : ℤ, (z:ℝ)=(x:V ℝ) i := by
    intro i
    exact (b.mem_span_iff_repr_mem ℤ x).mp (SetLike.coe_mem x) i
  choose v hv using hx'
  have he : (fun j => (v j:ℝ)) = (x:V ℝ) := funext hv
  refine ⟨v,?_,?_⟩
  · intro hz
    apply hx
    apply Subtype.ext
    change (x : V ℝ)=0
    rw [← he,hz]
    simp
    rfl
  intro i
  rw [he,abs_lt]
  exact hmem i (Set.mem_univ i)

theorem small_product (L : M ℝ) (h : |L.det|=1) :
    ∃ v : V ℤ, v ≠ 0 ∧
      let w := L *ᵥ fun j => (v j:ℝ)
      |w 0 * w 1 * w 2| < 1 := by
  let D : M ℝ := !![2/3,2/3,0;2/3,-2/3,0;0,0,1]
  have hd : |(D*L).det|=8/9 := by
    rw [Matrix.det_mul,abs_mul,h]
    unfold D
    simp [det_fin_three,I]
    norm_num
  obtain ⟨v,hv,hb⟩ := short_box _ hd
  let w := L *ᵥ fun j => (v j:ℝ)
  have hw : ∀ i, |(D *ᵥ w) i| < 1 := by
    intro i
    rw [show D *ᵥ w = (D*L) *ᵥ fun j => (v j:ℝ) from Matrix.mulVec_mulVec _ _ _]
    exact hb i
  refine ⟨v,hv,?_⟩
  have h₁ := hw 0
  have h₂ := hw 1
  have h₃ := hw 2
  simp only [Matrix.mulVec,vec3_dotProduct] at h₁ h₂ h₃
  change |2/3*w 0+2/3*w 1+0*w 2| < 1 at h₁
  change |2/3*w 0+(-2/3)*w 1+0*w 2| < 1 at h₂
  change |0*w 0+0*w 1+1*w 2| < 1 at h₃
  simp only [zero_mul,one_mul,zero_add,add_zero] at h₁ h₂ h₃
  have he₁ : (2/3*w 0+2/3*w 1)^2 < 1^2 := sq_lt_sq.mpr (by simpa using h₁)
  have he₂ : (2/3*w 0+(-2/3)*w 1)^2 < 1^2 := sq_lt_sq.mpr (by simpa using h₂)
  have hp : |w 0*w 1| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
  change |w 0*w 1*w 2| < 1
  rw [abs_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (abs_nonneg (w 2))]

#print axioms small_product
end ThreeCubesResearch.ICN.Hessian

import HBMTranslatedAngularWindow

/-! The angular window is the autocorrelation of the indicator of an
arc. Parseval with a shifted indicator yields the exact tent height. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedAngularOverlap
open MeasureTheory Set Complex AddCircle HBMTranslatedAngularWindow
open scoped ComplexConjugate InnerProductSpace

theorem inner_on {f g : ℝ→ℂ} (hf : MemLp f 2 (volume.restrict (Ioc 0 1)))
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) :
    HasSum (fun j : ℤ => conj (fourierCoeffOn (show (0:ℝ)<1 by norm_num) f j)*
      fourierCoeffOn (show (0:ℝ)<1 by norm_num) g j) (∫ x in 0..1,conj (f x)*g x) := by
  let fr := AddCircle.liftIoc 1 0 f
  let gr := AddCircle.liftIoc 1 0 g
  have hfr : MemLp fr 2 haarAddCircle := by apply MemLp.haarAddCircle;apply MemLp.memLp_liftIoc;simpa using hf
  have hgr : MemLp gr 2 haarAddCircle := by apply MemLp.haarAddCircle;apply MemLp.memLp_liftIoc;simpa using hg
  have h := (fourierBasis (T:=1)).hasSum_inner_mul_inner hfr.toLp hgr.toLp
  have coeffs (u : ℝ→ℂ) (l : MemLp (AddCircle.liftIoc 1 0 u) 2 haarAddCircle) (j : ℤ) :
      inner ℂ ((fourierBasis (T:=1)) j) l.toLp = fourierCoeffOn (show (0:ℝ)<1 by norm_num) u j := by
    rw [←HilbertBasis.repr_apply_apply,fourierBasis_repr,fourierCoeff_congr_ae l.coeFn_toLp,
      fourierCoeff_liftIoc_eq]
    simp
  have eval : inner ℂ hfr.toLp hgr.toLp=∫ x in 0..1,conj (f x)*g x := by
    rw [L2.inner_def]
    have eq : (fun z : AddCircle (1:ℝ) => inner ℂ ((hfr.toLp : Lp ℂ 2 haarAddCircle) z) ((hgr.toLp : Lp ℂ 2 haarAddCircle) z))=ᵐ[haarAddCircle]
        AddCircle.liftIoc 1 0 (fun x => conj (f x)*g x) := by
      filter_upwards [hfr.coeFn_toLp,hgr.coeFn_toLp] with z hz hw
      rw [hz,hw,RCLike.inner_apply']
      rfl
    rw [integral_congr_ae eq,AddCircle.integral_haarAddCircle,
      AddCircle.integral_liftIoc_eq_intervalIntegral]
    simp
  rw [eval] at h
  apply h.congr_fun
  intro j
  rw [←inner_conj_symm,coeffs f hfr,coeffs g hgr]

theorem shift {a δ : ℝ} (an : 0≤a) (dn : 0≤δ) (edge : a+δ≤1) (j : ℤ) :
    coeff a (a+δ) j=fourier (-j) (a : AddCircle (1:ℝ))*coeff 0 δ j := by
  rw [coeff_formula an (by linarith) edge,coeff_formula (le_refl 0) dn (by linarith),
      ←intervalIntegral.integral_const_mul]
  have eq (x : ℝ) : fourier (-j) ((x+a:ℝ):AddCircle (1:ℝ))=
      fourier (-j) (a:AddCircle (1:ℝ))*fourier (-j) (x:AddCircle (1:ℝ)) := by
    rw [add_comm,QuotientAddGroup.mk_add];simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  simp_rw [←eq]
  simpa [add_comm] using (intervalIntegral.integral_comp_add_right (f:=fun x : ℝ => fourier (-j) (x:AddCircle (1:ℝ))) (a:=0) (b:=δ) a).symm

theorem overlap {a δ : ℝ} (an : 0≤a) (dn : 0≤δ) (edge : a+δ≤1) :
    (∫ x in 0..1,conj (arc a (a+δ) x)*arc 0 δ x)=max 0 (δ-a) := by
  by_cases ad : a≤δ
  · have eq : (fun x => conj (arc a (a+δ) x)*arc 0 δ x)=(Ioc a δ).indicator (fun _ : ℝ => (1:ℂ)) := by
      funext x
      by_cases s : x∈Ioc a δ
      · have l : x∈Ioc a (a+δ) := ⟨s.1,s.2.trans (by linarith)⟩
        have r : x∈Ioc 0 δ := ⟨an.trans_lt s.1,s.2⟩
        simp [arc,l,r,s]
      · by_cases l : x∈Ioc a (a+δ)
        · have r : x∉Ioc 0 δ := fun h => s ⟨l.1,h.2⟩
          simp [arc,l,r,s]
        · simp [arc,l,s]
    rw [eq,restrict_arc an ad (by linarith),intervalIntegral.integral_const,max_eq_right (sub_nonneg.2 ad)]
    simp
  · rw [max_eq_left (by linarith : δ-a≤0)]
    have eq : (fun x => conj (arc a (a+δ) x)*arc 0 δ x)=fun _ : ℝ => (0:ℂ) := by
      funext x;by_cases l : x∈Ioc a (a+δ) <;> by_cases r : x∈Ioc 0 δ <;> by_cases s : x∈Ioc a δ <;>
        simp_all [arc,Set.mem_Ioc] <;> grind
    simp [eq]

/-- Exact complex angular expansion on the positive half-period. -/
theorem positive {a δ : ℝ} (an : 0≤a) (dp : 0<δ) (edge : a+δ≤1) :
    HasSum (fun j : ℤ => fourier j (a:AddCircle (1:ℝ))*(weight δ j:ℂ))
      ((max 0 (δ-a):ℝ)/δ : ℂ) := by
  have h := inner_on (memLp_arc a (a+δ)) (memLp_arc 0 δ)
  change HasSum (fun j : ℤ => conj (coeff a (a+δ) j)*coeff 0 δ j) _ at h
  rw [overlap an dp.le edge] at h
  apply (h.div_const (δ:ℂ)).congr_fun
  intro j
  rw [shift an dp.le edge,map_mul,fourier_neg,starRingEnd_self_apply, mul_assoc,
      ←normSq_eq_conj_mul_self,normSq_eq_norm_sq]
  simp only [weight,ofReal_div]
  ring

#print axioms inner_on
#print axioms shift
#print axioms overlap
#print axioms positive
end ThreeCubesResearch.HBMTranslatedAngularOverlap

import Dec28SAQuadratic

/-! An exact criterion which does not require A to divide r. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D r j z t Y d : ℤ} {U : Vec ℤ} {M V : Eis}

namespace Params

variable (p : Params n k C D U)

theorem coords_iff : Row n C D r Y d M V U ↔
    ∃ j z t : ℤ, p.first r j ∧ p.second r j z ∧ p.third r j t ∧
      C+3*tilt C r j ^ 2 = D*Y ∧ massForm n C D r j = M.norm*(D^3*d) ∧
      V = p.pair j z t := by
  constructor
  · intro w
    obtain ⟨j,hj⟩ := p.seed.necessary w
    rw [p.prod_eq] at hj
    obtain ⟨z,hz⟩ := p.second_exists w hj
    obtain ⟨t,ht⟩ := p.third_exists hj hz
    refine ⟨j,z,t,hj,hz,ht,?_,?_,?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 p.seed.data.anonzero)
      have h := w.base
      rw [show 3*r^2*B n C D r ^ 2 = 3*(r*B n C D r)^2 by ring,p.tilt_eq hj] at h
      linear_combination h
    · apply mul_left_cancel₀ (pow_ne_zero 2 p.seed.data.anonzero)
      rw [← p.mass_eq hj,w.factor,mul_assoc]
    have he : (A n C D:Eis) ≠ 0 := by exact_mod_cast p.seed.data.anonzero
    exact mul_left_cancel₀ (pow_ne_zero 2 he) (w.pair.symm.trans (p.pair_eq hj hz ht))
  rintro ⟨j,z,t,hj,hz,ht,hy,hd,rfl⟩
  apply row_of_equations p.seed.data
  · rw [show 3*r^2*B n C D r ^ 2 = 3*(r*B n C D r)^2 by ring,p.tilt_eq hj]
    linear_combination A n C D ^ 2 * hy
  · rw [p.mass_eq hj,hd,mul_assoc]
  exact p.pair_eq hj hz ht

theorem integral_iff :
    (∃ Y d : ℤ, ∃ M V : Eis, Row n C D r Y d M V U) ↔
      D ∣ C+3*r^2 ∧ ∃ j z : ℤ, p.first r j ∧ p.second r j z := by
  constructor
  · rintro ⟨Y,d,M,V,w⟩
    obtain ⟨j,z,_,hj,hz,_⟩ := p.coords_iff.mp w
    exact ⟨w.root_back p.seed.data,j,z,hj,hz⟩
  rintro ⟨hr,j,z,hj,hz⟩
  obtain ⟨t,ht⟩ := p.third_exists hj hz
  have dv : A n C D ∣ r*B n C D r := ⟨_,p.tilt_eq hj⟩
  obtain ⟨Y,hy⟩ := base_select p.seed.data hr dv
  obtain ⟨d,hd⟩ := factor_select p.seed.data hr dv
  exact ⟨Y,d,1,p.pair j z t,
    row_of_equations p.seed.data hy (by simpa using hd) (p.pair_eq hj hz ht)⟩

def proj (M : Eis) (r j : ℤ) :=
  ell M * (p.v*(1+3*C^3*j^2)+9*k*r*(3*p.q*r-2*p.l*p.H*j)) +
    3*diff M * (p.v*p.J₀*j-3*r*(p.q*p.G+3*C^2*r*j))

theorem proj_eq (hz : p.second r j z) (ht : p.third r j t) (M : Eis) :
    p.proj M r j = p.v*ell (M*p.pair j z t) := by
  unfold second at hz
  unfold third at ht
  rw [pair,ell_J]
  unfold proj realForm
  linear_combination 9*k*ell M * hz - 3*diff M * ht

/-- The only equality remaining after all integral divisibility tests. -/
def returns (M : Eis) (r j : ℤ) : Prop :=
  p.v*massForm n C D r j = D^3*M.norm*p.proj M r j

theorem closed_iff :
    (∃ Y d : ℤ, ∃ V : Eis, Row n C D r Y d M V U ∧ d = ell (M*V)) ↔
      D ∣ C+3*r^2 ∧ ∃ j z : ℤ, p.first r j ∧ p.second r j z ∧ p.returns M r j := by
  constructor
  · rintro ⟨Y,d,V,w,eq⟩
    obtain ⟨j,z,t,hj,hz,ht,_,hd,hv⟩ := p.coords_iff.mp w
    refine ⟨w.root_back p.seed.data,j,z,hj,hz,?_⟩
    unfold returns
    rw [hd,p.proj_eq hz ht,eq,hv]
    ring
  rintro ⟨hr,j,z,hj,hz,he⟩
  obtain ⟨t,ht⟩ := p.third_exists hj hz
  have dv : A n C D ∣ r*B n C D r := ⟨_,p.tilt_eq hj⟩
  obtain ⟨Y,hy⟩ := base_select p.seed.data hr dv
  refine ⟨Y,ell (M*p.pair j z t),p.pair j z t,?_,rfl⟩
  apply row_of_equations p.seed.data hy _ (p.pair_eq hj hz ht)
  rw [p.mass_eq hj]
  apply mul_left_cancel₀ p.v_ne
  unfold returns at he
  rw [p.proj_eq hz ht] at he
  linear_combination A n C D ^ 2 * he

theorem three_cubes (hr : D ∣ C+3*r^2) (hj : p.first r j)
    (hz : p.second r j z) (he : p.returns M r j) :
    ∃ x y z : ℤ, x^3+y^3+z^3 = n := by
  obtain ⟨Y,d,V,w,eq⟩ := (p.closed_iff (r:=r) (M:=M)).mpr ⟨hr,j,z,hj,hz,he⟩
  have hw := w.eq
  rw [eq,norm_formula,ell] at hw
  exact ⟨Y,-(M*V).re,-(M*V).im,by linear_combination hw⟩

#print axioms coords_iff
#print axioms integral_iff
#print axioms proj_eq
#print axioms closed_iff
#print axioms three_cubes

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra

import Dec29CubeNormLift

/-! A divisor of the Eisenstein entry that forces the exact third coordinate. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

def total (V : Eis) : ℤ := V.re+V.im

structure Split (k : ℤ) (B e : Eis) : Prop where
  ne : e≠0
  divides : (k:Eis)*star e∣B
  linear : total (B*e)=e.norm^2

variable {k : ℤ} {B e : Eis}

theorem linear_eq (k : ℤ) (e X : Eis) :
    total (((k:Eis)*star e*X)*e)=e.norm*(k*total X) := by
  have h : (k:Eis)*star e*X*e=(k:Eis)*(e.norm:Eis)*X := by
    rw [NormGrid.norm_eis]
    ring
  rw [h]
  simp [total]
  ring

theorem Split.factor (h : Split k B e) :
    ∃ X : Eis, B=(k:Eis)*star e*X ∧ k*total X=e.norm := by
  obtain ⟨X,hx⟩ := h.divides
  have j := h.linear
  rw [hx,linear_eq,pow_two] at j
  exact ⟨X,hx,mul_left_cancel₀ (EisensteinResidual.norm_pos h.ne).ne' j⟩

theorem factor_iff (ne : e≠0) : Split k B e ↔
    ∃ X : Eis, B=(k:Eis)*star e*X ∧ k*total X=e.norm := by
  refine ⟨Split.factor,?_⟩
  rintro ⟨X,t,q⟩
  exact ⟨ne,⟨X,t⟩,by rw [t,linear_eq,q,pow_two]⟩

theorem Split.cubes (h : Split k B e) :
    ∃ x y : ℤ, B.norm=k^3*(x^3+y^3) ∧ k*(x+y)=e.norm := by
  obtain ⟨X,hx,j⟩ := h.factor
  refine ⟨X.re,X.im,?_,j⟩
  rw [hx,map_mul,map_mul,QuadraticAlgebra.norm_star,←j]
  have t : (k:Eis).norm=k^2 := by simp
  rw [t,norm_formula,total]
  ring

theorem Split.read {n Z : ℤ} (h : Split k B e) (ne : k≠0)
    (l : n*k^3=Z^3+B.norm) :
    ∃ x y z : ℤ, Z=k*z ∧ k*(x+y)=e.norm ∧ n=x^3+y^3+z^3 := by
  obtain ⟨x,y,u,g⟩ := h.cubes
  rw [u] at l
  have t : k∣Z := by
    apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
    exact ⟨n-(x^3+y^3),by linear_combination -l⟩
  obtain ⟨z,rfl⟩ := t
  refine ⟨x,y,z,rfl,g,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 ne)
  linear_combination l

#print axioms factor_iff
#print axioms Split.cubes
#print axioms Split.read

end ThreeCubesResearch.CubeNorm

import CubicGapExceptionalSplitLevel

/-! Evaluation at the three intrinsic exceptional-level lines shows
which fixed prime factors can invalidate the full prime-power kernel lift. -/
namespace ThreeCubesResearch.CubicGapExceptionalLevelSupport
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalTangentChart TangentPencil
variable {K : Type*} [CommRing K]

def f (n x y z s t : K) := cubic (surface n (U x z)) (3*mix n (U x z) (J x y z))
  (3*mix n (J x y z) (U x z)) (surface n (J x y z)) s t

def b₀ (n x y z s t : K) := mixed (surface n (U x z)) (3*mix n (U x z) (J x y z))
  (3*mix n (J x y z) (U x z)) (surface n (J x y z)) (twist x y z) s t

def c₀ (n x y z s t : K) := level (surface n (U x z)) (3*mix n (U x z) (J x y z))
  (3*mix n (J x y z) (U x z)) (surface n (J x y z)) (twist x y z) s t

theorem rows (n x y z : K) :
    f n x y z 1 0=z^6-x^6 ∧ b₀ n x y z 1 0= -3*x^2*y^2*z^4*(x^3+z^3) ∧
    f n x y z (x^2*y^2*z) 1=x^3*z^3*(x^3+z^3)^3*(z^6-y^6) ∧
    b₀ n x y z (x^2*y^2*z) 1=3*x^5*y^2*z^7*(x^3+z^3)^3*(y^3+z^3) ∧
    f n x y z (-y^2*z^4) x=z^9*(x^3+z^3)^3*(x^6-y^6) ∧
    b₀ n x y z (-y^2*z^4) x= -3*x^2*y^2*z^13*(x^3+y^3)*(x^3+z^3)^3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    dsimp [f,b₀,cubic,mixed,polar,twist,cross,q₁,q₂,J,lin,U,V,surface,mix] <;> ring

theorem hom (n x y z s t m : K) :
    f n x y z (m*s) (m*t)=m^3*f n x y z s t ∧ b₀ n x y z (m*s) (m*t)=m^3*b₀ n x y z s t := by
  constructor <;> dsimp [f,b₀,cubic,mixed,polar] <;> ring

section Field
variable {K : Type*} [Field K]
theorem support (n x y z s t : K) (nz : x^3+y^3+z^3≠0) (three : (3:K)≠0)
    (xn : x≠0) (yn : y≠0) (zn : z≠0) (xy : x^6≠y^6) (xz : x^6≠z^6) (yz : y^6≠z^6)
    (dir : s≠0 ∨ t≠0) (bad : c₀ n x y z s t=0) :
    f n x y z s t≠0 ∧ b₀ n x y z s t≠0 ∧ s^2-twist x y z*t^2≠0 := by
  have sum {u v : K} (ne : u^6≠v^6) : u^3+v^3≠0 := by
    intro eqn; apply ne; linear_combination (u^3-v^3)*eqn
  have sx := sum xz
  have sy := sum yz
  have sw := sum xy
  have kn : twist x y z≠0 := by
    rw [discriminant]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr xn) yn) (pow_ne_zero _ zn)) nz
  have fact := CubicGapExceptionalSplitLevel.split_level n x y z s t
  change c₀ n x y z s t=_ at fact
  rw [bad] at fact
  have cases : t=0 ∨ s-t*x^2*y^2*z=0 ∨ s*x+t*y^2*z^4=0 := by
    simpa [mul_eq_zero,three,xn,zn,sx,nz,or_assoc] using fact.symm
  obtain ⟨f₁,b₁,f₂,b₂,f₃,b₃⟩ := rows n x y z
  have at₁ : f n x y z 1 0≠0 ∧ b₀ n x y z 1 0≠0 := by simp [f₁,b₁,sub_ne_zero.mpr xz.symm,three,xn,yn,zn,sx]
  have at₂ : f n x y z (x^2*y^2*z) 1≠0 ∧ b₀ n x y z (x^2*y^2*z) 1≠0 := by simp [f₂,b₂,sub_ne_zero.mpr yz.symm,three,xn,yn,zn,sx,sy]
  have at₃ : f n x y z (-y^2*z^4) x≠0 ∧ b₀ n x y z (-y^2*z^4) x≠0 := by rw [f₃,b₃]; simp [sub_ne_zero.mpr xy,three,xn,yn,zn,sx,sw]
  have res (u v m w : K) (mn : m≠0) (wn : w≠0) (h₁ : m*s=w*u) (h₂ : m*t=w*v)
      (atp : f n x y z u v≠0 ∧ b₀ n x y z u v≠0) : f n x y z s t≠0 ∧ b₀ n x y z s t≠0 := by
    obtain ⟨h,j⟩ := hom n x y z s t m
    obtain ⟨h',j'⟩ := hom n x y z u v w
    rw [h₁,h₂,h'] at h
    rw [h₁,h₂,j'] at j
    exact ⟨fun z => (mul_ne_zero (pow_ne_zero _ wn) atp.1) (by rw [h,z,mul_zero]),
      fun z => (mul_ne_zero (pow_ne_zero _ wn) atp.2) (by rw [j,z,mul_zero])⟩
  have both : f n x y z s t≠0 ∧ b₀ n x y z s t≠0 := by
    by_cases tn : t=0
    · subst t; exact res 1 0 1 s one_ne_zero (dir.resolve_right (not_ne_iff.mpr rfl)) (by ring) (by ring) at₁
    rcases cases.resolve_left tn with hi|hi
    · exact res _ _ 1 t one_ne_zero tn (by linear_combination hi) (by ring) at₂
    · exact res _ _ x t xn tn (by linear_combination hi) (by ring) at₃
  refine ⟨both.1,both.2,?_⟩
  intro zero
  have eqn := bad_input (surface n (U x z)) (3*mix n (U x z) (J x y z))
    (3*mix n (J x y z) (U x z)) (surface n (J x y z)) (twist x y z) s t
  change c₀ n x y z s t-3*twist x y z*f n x y z s t=_ at eqn
  rw [bad,zero,neg_zero,zero_mul,zero_sub,neg_eq_zero] at eqn
  exact (mul_ne_zero (mul_ne_zero three kn) both.1) eqn
end Field

#print axioms rows
#print axioms support
end ThreeCubesResearch.CubicGapExceptionalLevelSupport

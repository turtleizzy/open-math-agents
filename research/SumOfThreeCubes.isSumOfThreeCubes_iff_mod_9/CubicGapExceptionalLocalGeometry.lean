import CubicGapExceptionalFiniteLines

/-! Singular reductions of the exceptional conic and the finite set of
residue conditions that can cause common input poles. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalLocalGeometry
open CubicGapExceptionalContraction Polynomial

variable {K : Type*} [Field K]
def dx (a b c x y : K) := 3*a*x^2+2*b*x*y+c*y^2
def dy (b c d x y : K) := b*x^2+2*c*x*y+3*d*y^2
def hessian (a b c d x y : K) := (b^2-3*a*c)*x^2+(b*c-9*a*d)*x*y+(c^2-3*b*d)*y^2

theorem pole_hessian {a b c d x y : K} (f : cubic a b c d x y=0)
    (simple : dx a b c x y≠0 ∨ dy b c d x y≠0) : hessian a b c d x y≠0 := by
  intro h
  have l : dx a b c x y^2=hessian a b c d x y*y^2+3*(3*a*x+b*y)*cubic a b c d x y := by
    unfold dx hessian cubic; ring
  have r : dy b c d x y^2=hessian a b c d x y*x^2+3*(c*x+3*d*y)*cubic a b c d x y := by
    unfold dy hessian cubic; ring
  rcases simple with e|e
  · exact (pow_ne_zero 2 e) (by simpa only [f,h,zero_mul,mul_zero,add_zero] using l)
  · exact (pow_ne_zero 2 e) (by simpa only [f,h,zero_mul,mul_zero,add_zero] using r)

theorem pole_direction {a b c d s t x y : K} (nz : x≠0 ∨ y≠0)
    (f : cubic a b c d x y=0) (q : polar a b c d s t x y=0)
    (simple : dx a b c x y≠0 ∨ dy b c d x y≠0) :
    ∃ z : K, s=z*x ∧ t=z*y := by
  have e : dx a b c x y*x+dy b c d x y*y=0 := by
    dsimp [dx,dy]; unfold cubic at f; linear_combination 3*f
  have h : dx a b c x y*s+dy b c d x y*t=0 := by
    dsimp [dx,dy]; unfold polar at q; linear_combination q
  have cross : x*t-y*s=0 := by
    rcases simple with nn|nn
    · exact (mul_eq_zero.mp (show dx a b c x y*(x*t-y*s)=0 by linear_combination t*e-y*h)).resolve_left nn
    · exact (mul_eq_zero.mp (show dy b c d x y*(x*t-y*s)=0 by linear_combination x*h-s*e)).resolve_left nn
  rcases nz with xx|yy
  · refine ⟨s/x,by field_simp,?_⟩; field_simp; linear_combination cross
  · refine ⟨t/y,?_,by field_simp⟩; field_simp; linear_combination -cross

theorem singular_direction_safe {a b c d s t x y : K} (dir : s≠0 ∨ t≠0)
    (nz : x≠0 ∨ y≠0) (sing : hessian a b c d s t=0)
    (null : polar a b c d s t x y=0)
    (simple : cubic a b c d x y=0 → dx a b c x y≠0 ∨ dy b c d x y≠0) :
    cubic a b c d x y≠0 := by
  intro zero
  obtain ⟨z,sz,tz⟩ := pole_direction nz zero null (simple zero)
  have zn : z≠0 := by rintro rfl; rcases dir with ne|ne <;> simp_all
  have eqn : z^2*hessian a b c d x y=0 := by
    dsimp [hessian] at sing ⊢; rw [sz,tz] at sing; linear_combination sing
  exact pole_hessian zero (simple zero) ((mul_eq_zero.mp eqn).resolve_left (pow_ne_zero _ zn))

theorem bad_parameter_pair {a b c d k s t x y r : K}
    (levelEq : k*polar a b c d s t x y=r^2*level a b c d k s t)
    (prim : r≠0 ∨ x≠0 ∨ y≠0)
    (zero : x+r*s=0 ∧ y+r*t=0 ∨ x-r*s=0 ∧ y-r*t=0) :
    level a b c d k s t=3*k*cubic a b c d s t := by
  have rn : r≠0 := by
    intro z; rcases zero with ⟨h,h'⟩|⟨h,h'⟩ <;> simp_all
  have e : r^2*(level a b c d k s t-3*k*cubic a b c d s t)=0 := by
    rcases zero with ⟨h,j⟩|⟨h,j⟩
    · rw [eq_neg_of_add_eq_zero_left h,eq_neg_of_add_eq_zero_left j] at levelEq
      unfold polar cubic at *; linear_combination -levelEq
    · rw [sub_eq_zero.mp h,sub_eq_zero.mp j] at levelEq
      unfold polar cubic at *; linear_combination -levelEq
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero _ rn))

theorem simultaneous_poles {a b c d k s t x y r : K} (kn : k≠0) (two : (2:K)≠0)
    (levelEq : k*polar a b c d s t x y=r^2*level a b c d k s t)
    (prim : r≠0 ∨ x≠0 ∨ y≠0)
    (plus : cubic a b c d (x+r*s) (y+r*t)=0) (minus : cubic a b c d (x-r*s) (y-r*t)=0)
    (simple : cubic a b c d x y=0 → dx a b c x y≠0 ∨ dy b c d x y≠0) :
    (r=0 ∧ cubic a b c d s t=0) ∨ (r≠0 ∧ level a b c d k s t+k*cubic a b c d s t=0) := by
  by_cases rz : r=0
  · subst r
    simp only [zero_mul,add_zero] at plus
    have z := (mul_eq_zero.mp (show k*polar a b c d s t x y=0 by simpa using levelEq)).resolve_left kn
    obtain ⟨u,hs,ht⟩ := pole_direction (prim.resolve_left (by simp)) plus z (simple plus)
    refine Or.inl ⟨rfl,?_⟩
    rw [hs,ht]; dsimp [cubic] at plus ⊢; linear_combination u^3*plus
  · apply Or.inr; refine ⟨rz,?_⟩
    have e : (2*r^3)*(level a b c d k s t+k*cubic a b c d s t)=0 := by
      dsimp [polar,cubic] at plus minus levelEq ⊢
      linear_combination k*plus-k*minus-2*r*levelEq
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero two (pow_ne_zero _ rz))

#print axioms singular_direction_safe
#print axioms bad_parameter_pair
#print axioms simultaneous_poles
end ThreeCubesResearch.CubicGapExceptionalLocalGeometry

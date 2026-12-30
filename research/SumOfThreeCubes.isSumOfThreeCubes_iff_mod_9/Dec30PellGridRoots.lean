import Dec30PellGridLinear

/-! Split parameters and a nonzero anchor on the multiplicative group at good reduction. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

variable {F : Type*} [Field F] {N u v L r x y Z W : F}

theorem roots (un : u≠0) (vn : v≠0) (l : L=v^3-4*u^3) (rr : r^2=v*L)
    (tn : (2:F)≠0) (rn : r≠0) :
    ∃ x y s : F, x≠0 ∧ y≠0 ∧ x≠y ∧ s≠0 ∧ x+y= -1 ∧
      x*y=s^3 ∧ v*s=u ∧ L=v^3*(x-y)^2 ∧ r=v^2*(x-y) := by
  let d := r/v^2
  let s := u/v
  let x := (d-1)/2
  let y := (-1-d)/2
  have de : r=v^2*d := by unfold d;field_simp
  have se : v*s=u := by unfold s;field_simp
  have eq : x-y=d := by unfold x y;field_simp;ring
  have es : x+y= -1 := by unfold x y;field_simp;ring
  have le : L=v^3*(x-y)^2 := by
    apply mul_left_cancel₀ vn
    rw [← rr,de,eq];ring
  have pr : x*y=s^3 := by
    apply mul_left_cancel₀ (show 4*v^3≠0 by rw [show (4:F)=2*2 by ring];positivity)
    linear_combination le-l+v^3*(x+y-1)*es-4*((v*s)^2+v*s*u+u^2)*se
  have sn : s≠0 := by unfold s;positivity
  have nz : x*y≠0 := pr.symm ▸ pow_ne_zero _ sn
  refine ⟨x,y,s,left_ne_zero_of_mul nz,right_ne_zero_of_mul nz,?_,sn,es,pr,se,le,by rw [eq];exact de⟩
  intro h
  rw [← eq,h,sub_self,mul_zero] at de
  exact rn de

theorem anchor (vn : v≠0) (nn : N≠0) (xn : x≠0) (yn : y≠0) (tn : (2:F)≠0)
    (eq : Z*W=4*v^6*N^2*(x*y)) :
    ∃ z : F, z≠0 ∧ Z=2*v^3*N*x*z ∧ W*z=2*v^3*N*y := by
  have b : 2*v^3*N*x≠0 := by positivity
  have e : Z*W≠0 := by rw [eq,show (4:F)=2*2 by ring];positivity
  exact ⟨Z/(2*v^3*N*x),div_ne_zero (left_ne_zero_of_mul e) b,by field_simp,
    by field_simp;linear_combination eq⟩

#print axioms roots
#print axioms anchor

end ThreeCubesResearch.PellGrid

import Dec30QCSurgeLine

/-! A tangent line cuts the cubic in a repeated root and one explicitly given residual factor. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def side (P L : Vec) := cube L • P-(3*polar P L) • L

theorem side_level (a : cube P=n*E^3) (b : polar v P=0) :
    cube (side P v)=n*(cube v*E)^3 := by
  have t (x y : ℤ) : cube (x • P-y • v)=x^3*cube P+3*x*y^2*polar P v-y^3*cube v := by
    simp only [cube,polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination -3*x^2*y*b
  rw [side,t,a]
  ring

theorem side_det (b : polar v P=0) : polar v (side P v)=3*cube v*polar P v^2 := by
  have t (x y : ℤ) : polar v (x • P-y • v)= -2*x*y*polar P v+y^2*cube v := by
    simp only [cube,polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination x^2*b
  rw [side,t]
  ring

theorem side_linear (e : dot W P=E*t) (u : dot W v=0) (z : ℤ) :
    dot W (z • side P v)=z*(cube v*E)*t := by
  rw [MeshContact.dot_scale,side,swap_dot,MeshContact.dot_sub,swap_dot _ W,swap_dot _ W,
    MeshContact.dot_scale,MeshContact.dot_scale,e,u]
  ring

theorem split_level (a : cube P=n*E^3) (b : polar v P=0)
    (l : (q:ℤ) ∣ cube U-n)
    (h : ∀ j, (q:ℤ) ∣ z*(E*U j-P j)-y*v j) :
    (q:ℤ) ∣ y^2*(3*z*polar P v+y*cube v) := by
  have eq : cube (z • P+y • v)-z^3*cube P=y^2*(3*z*polar P v+y*cube v) := by
    simp only [cube,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at b ⊢
    linear_combination 3*z^2*y*b
  have c : (q:ℤ) ∣ cube (z • P+y • v)-cube ((z*E) • U) := by
    apply MeshSharp.cube_congr
    intro i
    rw [show (z • P+y • v) i-((z*E) • U) i= -(z*(E*U i-P i)-y*v i) by simp;ring]
    exact dvd_neg.mpr (h i)
  rw [Stride.cube_scale] at c
  rw [← eq,a,show cube (z • P+y • v)-z^3*(n*E^3)=
    cube (z • P+y • v)-(z*E)^3*cube U+(z*E)^3*(cube U-n) by ring]
  exact dvd_add c (dvd_mul_of_dvd_right l _)

theorem side_near (u : (q:ℤ) ∣ 3*z*polar P v+y*cube v)
    (h : ∀ j, (q:ℤ) ∣ z*(E*U j-P j)-y*v j) (j) :
    (q:ℤ) ∣ (z • side P v) j-z*(cube v*E)*U j := by
  rw [show (z • side P v) j-z*(cube v*E)*U j=
    -cube v*(z*(E*U j-P j)-y*v j)-(3*z*polar P v+y*cube v)*v j by
    simp only [side,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring]
  exact dvd_sub (dvd_mul_of_dvd_right (h j) _) (dvd_mul_of_dvd_left u _)

#print axioms side_level
#print axioms side_det
#print axioms split_level
#print axioms side_near
end
end Surge

end ThreeCubesResearch.QC

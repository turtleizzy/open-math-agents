import TangentBoundaryLattice

/-! Exact mixed-coefficient tests for the common content of tangent points. -/
namespace ThreeCubesResearch.TangentLineContent

open CubicPath TangentPencil

/-- In a primitive two-column chart, the common vanishing of a linear
combination of the columns forces its two coefficients to vanish. -/
theorem two_columns {R : Type*} [CommRing R] {P V : Point R} {u v : R}
    {i j : Fin 4} (minor : IsUnit (P i*V j-P j*V i)) :
    (∀ k, u*P k-v*V k=0) ↔ u=0 ∧ v=0 := by
  constructor
  · intro z
    constructor
    · apply minor.mul_left_inj.mp
      linear_combination V j*z i-V i*z j
    · apply minor.mul_left_inj.mp
      linear_combination P j*z i-P i*z j
  · rintro ⟨rfl,rfl⟩ k
    ring

theorem common_zero {R : Type*} [CommRing R] {n : R} {P V : Point R}
    {i j : Fin 4} (minor : IsUnit (P i*V j-P j*V i)) (h3 : IsUnit (3:R)) :
    (∀ k, third n P V k=0) ↔ surface n V=0 ∧ mix n V P=0 := by
  change (∀ k, surface n V*P k-3*mix n V P*V k=0) ↔ _
  rw [two_columns minor]
  constructor
  · rintro ⟨lhs,rhs⟩
    exact ⟨lhs,h3.mul_right_inj.mp (by simpa using rhs)⟩
  · rintro ⟨lhs,rhs⟩
    simp [lhs,rhs]

/-- The coefficient system obtained by writing x=Ay+Bw and z=Cy+Dw.
Even over a ring with nilpotents the off-diagonal entries vanish exactly
as soon as the diagonal minor and diagonal entries are units. -/
theorem mixed_diagonal {R : Type*} [CommRing R] {A B C D : R}
    (unit : IsUnit (A*D*(A*D-B*C))) (h1 : A^2*B+C^2*D=0)
    (h2 : A*B^2+C*D^2=0) : B=0 ∧ C=0 := by
  constructor
  · apply unit.mul_right_inj.mp
    linear_combination D^2*h1-C*D*h2
  · apply unit.mul_right_inj.mp
    linear_combination A^2*h2-A*B*h1

/-- In a Grassmannian chart near a reduced diagonal line, lying on the cubic
over the complete residue ring is exactly the diagonal pair of cube equations. -/
theorem diagonal_chart {R : Type*} [CommRing R] {A B C D n : R}
    (unit : IsUnit (A*D*(A*D-B*C))) :
    (A^3+C^3+1=0 ∧ A^2*B+C^2*D=0 ∧ A*B^2+C*D^2=0 ∧ B^3+D^3=n) ↔
    (B=0 ∧ C=0 ∧ A^3= -1 ∧ D^3=n) := by
  constructor
  · rintro ⟨a,h1,h2,d⟩
    obtain ⟨rfl,rfl⟩ := mixed_diagonal unit h1 h2
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,zero_add] at a d
    exact ⟨rfl,rfl,by linear_combination a,d⟩
  · rintro ⟨rfl,rfl,ha,hd⟩
    simp [ha,hd]

/-- Higher-power extraction of the ordinary coordinate-pair condition from
the first three moments; all denominators required for extraction are displayed. -/
theorem unit_moments {R : Type*} [CommRing R] {A B C r s t : R}
    (ha : IsUnit A) (hb : IsUnit B) (hs : IsUnit s) (ht : IsUnit t)
    (hrs : IsUnit (r-s)) (hrt : IsUnit (r-t))
    (one : A*r+B*s+C*t=0) :
    (A*r^2+B*s^2+C*t^2=0 ∧ A*r^3+B*s^3+C*t^3=0) ↔ r=0 ∧ B+C=0 := by
  constructor
  · rintro ⟨two,three⟩
    have rz : r=0 := by
      apply ((ha.mul hrs).mul hrt).mul_right_inj.mp
      linear_combination three-(s+t)*two+s*t*one
    have st : s=t := by
      apply (hb.mul hs).mul_right_inj.mp
      rw [rz] at two one
      linear_combination two-t*one
    refine ⟨rz,ht.mul_left_inj.mp ?_⟩
    rw [rz,st] at one
    linear_combination one
  · rintro ⟨rfl,hbc⟩
    have st : s=t := by
      apply hb.mul_right_inj.mp
      linear_combination one-t*hbc
    rw [st]
    constructor <;> simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_add]
    · linear_combination t^2*hbc
    · linear_combination t^3*hbc

/-- Over a residue field, any rank-two parameterization annihilating a smooth
diagonal cubic matches two coordinate pairs. The arbitrary nonzero coefficients
let any pivot rows be chosen before relabeling the two pairs. -/
theorem reduced_line_shape {K : Type*} [Field K] {A B C D h k g j : K}
    (hh : h≠0) (hk : k≠0) (hg : g≠0) (hj : j≠0)
    (pure1 : g+h*A^3+k*C^3=0) (pure2 : j+h*B^3+k*D^3=0)
    (m1 : h*A^2*B+k*C^2*D=0) (m2 : h*A*B^2+k*C*D^2=0) :
    (A≠0 ∧ D≠0 ∧ B=0 ∧ C=0) ∨ (B≠0 ∧ C≠0 ∧ A=0 ∧ D=0) := by
  have det : A*D-B*C≠0 := by
    intro dz
    have bz : g*B=0 := by linear_combination B*pure1-A*m1+k*C^2*dz
    have dd : g*D=0 := by linear_combination D*pure1-C*m1-h*A^2*dz
    have b0 := (mul_eq_zero.mp bz).resolve_left hg
    have d0 := (mul_eq_zero.mp dd).resolve_left hg
    simp [b0,d0,hj] at pure2
  have ab : h*(A*B)*(A*D-B*C)=0 := by linear_combination D*m1-C*m2
  have cd : k*(C*D)*(A*D-B*C)=0 := by linear_combination A*m2-B*m1
  have zeros1 := mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ab).resolve_right det)).resolve_left hh)
  have zeros2 := mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp cd).resolve_right det)).resolve_left hk)
  rcases zeros1 with az|bz
  · right
    have bn : B≠0 := by intro z; simp [az,z] at det
    have cn : C≠0 := by intro z; simp [az,z] at det
    exact ⟨bn,cn,az,zeros2.resolve_left cn⟩
  · left
    have an : A≠0 := by intro z; simp [bz,z] at det
    have dn : D≠0 := by intro z; simp [bz,z] at det
    exact ⟨an,dn,bz,zeros2.resolve_right dn⟩

/-- When the shifted quadratic moment gains one more factor, an index-m
congruence at the target removes m³ from every raw tangent coordinate.
The criterion only asks for m | 3J, so m=3 works automatically when 27 | n. -/
theorem triple_lift_content {n a b c d r m x y z e : ℤ}
    (on : a^3+b^3+c^3=n*d^3)
    (tg : a^2*(r*a+m*x)+b^2*(r*b+m*y)+c^2*(r*c+m*z)=n*d^2*e)
    (mn : m^3∣n) (mj : m∣3*(a*x^2+b*y^2+c*z^2)) (i : Fin 4) :
    m^3∣third n ![a,b,c,d] ![r*a+m*x,r*b+m*y,r*c+m*z,e] i := by
  obtain ⟨N,hN⟩ := mn
  obtain ⟨J,hJ⟩ := mj
  have ss : m^3 ∣ surface n ![r*a+m*x,r*b+m*y,r*c+m*z,e] := by
    refine ⟨N*(3*r^2*d^2*e-2*r^3*d^3-e^3)+r*J+x^3+y^3+z^3,?_⟩
    change (r*a+m*x)^3+(r*b+m*y)^3+(r*c+m*z)^3-n*e^3=_
    linear_combination 3*r^2*tg-2*r^3*on+(3*r^2*d^2*e-2*r^3*d^3-e^3)*hN+r*m^2*hJ
  have qq : m^3 ∣ 3*mix n ![r*a+m*x,r*b+m*y,r*c+m*z,e] ![a,b,c,d] := by
    refine ⟨3*N*(2*r*d^2*e-r^2*d^3-d*e^2)+J,?_⟩
    change 3*((r*a+m*x)^2*a+(r*b+m*y)^2*b+(r*c+m*z)^2*c-n*e^2*d)=_
    linear_combination 6*r*tg-3*r^2*on+3*(2*r*d^2*e-r^2*d^3-d*e^2)*hN+m^2*hJ
  exact dvd_sub (dvd_mul_of_dvd_left ss _) (dvd_mul_of_dvd_left qq _)

/-- The tangent's quadratic polar vanishes at a flex of the Fermat boundary. -/
theorem flex_quadratic {a b c m x y z : ℤ} (bu : IsCoprime m b)
    (mc : m∣c) (mab : m∣a^3+b^3) (lin : m∣a^2*x+b^2*y+c^2*z) :
    m∣a*x^2+b*y^2+c*z^2 := by
  obtain ⟨C,hC⟩ := mc
  obtain ⟨F,hF⟩ := mab
  obtain ⟨L,hL⟩ := lin
  apply (bu.pow_right (n:=4)).dvd_of_dvd_mul_left
  refine ⟨a*b*F*x^2+b*(b^2*y-a^2*x)*(L-C*c*z)+C*b^4*z^2,?_⟩
  linear_combination a*b*x^2*hF+b*(b^2*y-a^2*x)*hL+
    (b^4*z^2-b*(b^2*y-a^2*x)*c*z)*hC

/-- At a target multiple of m³ with flex reduction, a single congruence on
the tangent direction removes the whole cube at once. -/
theorem target_flex_cube {n a b c d r m x y z e : ℤ} (hm : m≠0)
    (on : a^3+b^3+c^3=n*d^3)
    (tg : a^2*(r*a+m*x)+b^2*(r*b+m*y)+c^2*(r*c+m*z)=n*d^2*e)
    (mn : m^3∣n) (mc : m∣c) (bu : IsCoprime m b) (i : Fin 4) :
    m^3∣third n ![a,b,c,d] ![r*a+m*x,r*b+m*y,r*c+m*z,e] i := by
  obtain ⟨N,hN⟩ := mn
  obtain ⟨C,hC⟩ := mc
  have mab : m∣a^3+b^3 := ⟨m^2*N*d^3-C*c^2,by linear_combination on+d^3*hN-c^2*hC⟩
  have lin : m∣a^2*x+b^2*y+c^2*z := by
    refine ⟨m*N*d^2*(e-r*d),?_⟩
    apply mul_left_cancel₀ hm
    linear_combination tg-r*on+d^2*(e-r*d)*hN
  apply triple_lift_content on tg ⟨N,hN⟩ _ i
  exact dvd_mul_of_dvd_right (flex_quadratic bu ⟨C,hC⟩ mab lin) _

#print axioms target_flex_cube
#print axioms triple_lift_content
#print axioms reduced_line_shape
#print axioms common_zero
#print axioms diagonal_chart
#print axioms unit_moments
end ThreeCubesResearch.TangentLineContent

import Dec26GUSplit

/-! The split product test and a monic cubic characterizing its image. -/

namespace ThreeCubesResearch.GUSplit

def Level (b c d h : ℤ) : ℤ := 4*b^3+9*h*b^2*c^2-d^6*h^3

def Source (n : ℤ) : Prop :=
  ∃ b c d h a : ℤ, 0 < d ∧ IsCoprime c d ∧ d*a=3*(b+2*h*c^2) ∧
    2 ∣ d^2*h+c*a ∧ 4*n=Level b c d h

theorem level_identity {b c d h a : ℤ} (ea : d*a=3*(b+2*h*c^2)) :
    Level b c d h=4*(b+3*h*c^2)^3-(d^2*h)^3-3*(d^2*h)*(-c*a)^2 := by
  unfold Level
  linear_combination 3*h*c^2*(d*a+3*(b+2*h*c^2))*ea

theorem row_of_root {s r z : ℤ} {b : ℚ} (hs : s≠0)
    (rt : b^3+3*z*b^2=4*(z:ℚ)^3-3*s*(r:ℚ)^2) :
    ∃ B t : ℚ, Row s r z B t := by
  have eq : ((z:ℚ)-b)*(b+2*z)^2=3*s*(r:ℚ)^2 := by linear_combination -rt
  by_cases he : b+2*z=0
  · have nr : (r:ℚ)=0 := by
      rw [he,zero_pow (by decide),mul_zero] at eq
      have sn : (s:ℚ)≠0 := by exact_mod_cast hs
      exact eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero (by decide) sn))
    exact ⟨z,0,by simp [Row,nr]⟩
  · refine ⟨b,-(r:ℚ)/(b+2*z),?_,?_⟩
    · have eq' := (eq_div_iff (pow_ne_zero 2 he)).mpr eq
      rw [div_pow,neg_sq,←mul_div_assoc,←eq']
      ring
    · field_simp

theorem source_points {n : ℤ} (h : Source n) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ ∃ b t : ℚ, Row (-(x+y)) (x-y) z b t := by
  obtain ⟨b,c,d,g,a,hd,cp,ha,⟨u,hu⟩,hn⟩ := h
  have sum : -(-u+(u-d^2*g))=d^2*g := by ring
  have dif : -u-(u-d^2*g)= -c*a := by linear_combination hu
  refine ⟨-u,u-d^2*g,b+3*g*c^2,?_,b,(c:ℚ)/d,?_⟩
  · have e := (hn.trans (level_identity (c:=c) ha))
    rw [← sum,← dif] at e
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination -e
  · rw [sum,dif]
    exact lattice_row (h:=g) (a:=a) ⟨hd,cp,rfl,rfl,rfl,ha⟩

theorem points_source {x y z : ℤ} {b t : ℚ} (pt : Row (-(x+y)) (x-y) z b t) :
    Source (x^3+y^3+z^3) := by
  obtain ⟨B,h,a,_,hd,cp,hs,hr,hz,ha⟩ := row_lattice pt
  refine ⟨B,t.num,t.den,h,a,hd,cp,ha,⟨-x,by linear_combination -hs+hr⟩,?_⟩
  rw [level_identity (c:=t.num) ha,← hz,← hs,← hr]
  ring

/-- Exact characterization of the outputs of the split construction.
A rational root suffices, and any root is integral. -/
theorem source_iff (n : ℤ) : Source n ↔
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧
      ∃ b : ℚ, b^3+3*z*b^2=4*n-((x:ℚ)+y)^3 := by
  constructor
  · intro hn
    obtain ⟨x,y,z,rfl,b,t,hp⟩ := source_points hn
    refine ⟨x,y,z,rfl,b,?_⟩
    rw [row_root hp]
    push_cast
    ring
  · rintro ⟨x,y,z,rfl,b,rt⟩
    by_cases he : -(x+y)=0
    · have hxy : y= -x := by omega
      rw [hxy,show x^3+(-x)^3+z^3=z^3 by ring]
      have hp : Row (-(0+0)) (0-0) z z 0 := by simp [Row]
      simpa using points_source hp
    · obtain ⟨B,t,pt⟩ := row_of_root (r:=x-y) (z:=z) (b:=b) he (by
        push_cast
        push_cast at rt
        linear_combination rt)
      exact points_source pt

theorem source_sum {n : ℤ} (h : Source n) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨x,y,z,hn,_⟩ := source_points h
  exact ⟨x,y,z,hn⟩

#print axioms source_iff
#print axioms source_sum

end ThreeCubesResearch.GUSplit

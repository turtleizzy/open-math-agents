import Dec28SANull

/-! Changing the inner parameter by a multiple of uv² and following the quotient coordinates. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r j z t b h a L : ℤ} {U : Vec ℤ}

variable (p : Params n k C D U)

def step (h : ℤ) := p.u*p.v^2*h

def jump (r h : ℤ) := 3*h*(C+3*r^2+3*r*p.step h+p.step h^2)

theorem step_mul (h : ℤ) : p.step h = p.u*p.v*(p.v*h) := by unfold step; ring

theorem jump_step (hj : p.first r j) (h : ℤ) :
    p.first (r+p.step h) (j+p.v*p.jump r h) := by
  unfold first at hj ⊢
  unfold jump
  rw [show 3*(r+p.step h)*(C+(r+p.step h)^2) =
      3*r*(C+r^2)+3*p.step h*(C+3*r^2+3*r*p.step h+p.step h^2) by ring,hj,p.step_mul]
  ring

theorem z_step (hz : p.second r j z) (h L : ℤ) :
    ∃ z' : ℤ, p.second (r+p.step h) (j+p.v*L) z' := by
  refine ⟨z+p.u*p.v*h*(3*p.q*(2*r+p.step h)-2*p.l*p.H*j)
    -2*p.l*p.H*(r+p.step h)*L,?_⟩
  unfold second at hz ⊢
  unfold step
  linear_combination hz

theorem t_step (ht : p.third r j t) (h L : ℤ) :
    ∃ t' : ℤ, p.third (r+p.step h) (j+p.v*L) t' ∧
      t+9*C^2*r^2*L ≡ t' [ZMOD p.v] := by
  refine ⟨t+p.u*p.v*h*(3*p.q*p.G+9*C^2*(2*r+p.step h)*j)
    +9*C^2*(r+p.step h)^2*L,?_,?_⟩
  · unfold third at ht ⊢
    unfold step
    linear_combination ht
  exact Int.modEq_iff_dvd.mpr ⟨p.u*h*(3*p.q*p.G+9*C^2*(2*r+p.step h)*j)
    +9*C^2*p.u*p.v*h*(2*r+p.step h)*L,by unfold step; ring⟩

theorem step_mod (hb : b ∣ p.v) (r h : ℤ) : r ≡ r+p.step h [ZMOD b] := by
  rw [Int.modEq_iff_dvd,add_sub_cancel_left,p.step_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hb _) _

theorem jump_mod (hb : b ∣ p.v) (hr : b ∣ C+r^2) (h : ℤ) :
    54*C^4*h ≡ 9*C^2*r^2*p.jump r h [ZMOD b] := by
  have ha : b ∣ p.step h := by
    rw [p.step_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hb _) _
  have e : -C ≡ r^2 [ZMOD b] := Int.modEq_iff_dvd.mpr
    (by rw [sub_neg_eq_add,add_comm]; exact hr)
  have f : -6*h*C ≡ p.jump r h [ZMOD b] := by
    rw [Int.modEq_iff_dvd,show p.jump r h - -6*h*C =
        9*h*(C+r^2)+3*h*p.step h*(3*r+p.step h) by unfold jump; ring]
    exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
  rw [show 54*C^4*h=9*C^2*(-C)*(-6*h*C) by ring]
  exact (e.mul_left (9*C^2)).mul f

theorem target_step (hb : b ∣ p.v) (hr : b ∣ C+r^2) (ht : p.third r j t) (h : ℤ) :
    ∃ t' : ℤ, p.third (r+p.step h) (j+p.v*p.jump r h) t' ∧
      p.J₀*j-t-54*C^4*h ≡ p.J₀*(j+p.v*p.jump r h)-t' [ZMOD b] := by
  obtain ⟨t',ht',he⟩ := p.t_step ht h (p.jump r h)
  have e := ((p.jump_mod hb hr h).add_left t).trans (he.of_dvd hb)
  have f : j ≡ j+p.v*p.jump r h [ZMOD b] :=
    Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hb _)
  rw [sub_sub]
  exact ⟨t',ht',(f.mul_left p.J₀).sub e⟩

#print axioms jump_step
#print axioms z_step
#print axioms t_step
#print axioms jump_mod
#print axioms target_step

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

import Dec28SAJet

/-! The error of the return equation has an invertible first-order coefficient. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d b : ℤ} {U : Vec ℤ} {M V : Eis}
variable (p : Params n k C D U)

def deriv (M : Eis) (r : ℤ) := p.projSlope M r*(54*C^4*(D^3*M.norm))

def move (M : Eis) (i : ℤ) := p.step (D^3*M.norm*i)

theorem move_add (M : Eis) (i j : ℤ) : p.move M (i+j) = p.move M i+p.move M j := by
  unfold move step
  ring

theorem move_mod (hb : b ∣ p.v) (r : ℤ) (M : Eis) (i : ℤ) :
    r ≡ r+p.move M i [ZMOD b] := p.step_mod hb _ _

theorem deriv_unit (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r) :
    IsCoprime b (p.deriv M r) := by
  obtain ⟨_,_,hv,_⟩ := p.local_iff.mp ⟨Y,d,M,V,w⟩
  have hr := cp.dvd_of_dvd_mul_left (dvd_trans hb hv)
  have h := (p.shift_row w hb cp).2.1.of_mul_right_left
  have h₅₄ : IsCoprime p.v 54 := by
    simpa using p.v_two.mul_right (p.v_three.pow_right (n:=3))
  have h₁ := (h₅₄.mul_right (p.v_C.pow_right (n:=4))).of_isCoprime_of_dvd_left hb
  exact (p.slope_unit hb hr h.of_mul_right_right).mul_right (h₁.mul_right h)

theorem displace (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r) (i : ℤ) :
    ∃ Y' d' : ℤ, ∃ V' : Eis, Row n C D (r+p.move M i) Y' d' M V' U ∧
      p.G*(d-ell (M*V))+p.deriv M r*i ≡ p.G*(d'-ell (M*V')) [ZMOD b*i] ∧
      d ≡ d' [ZMOD b*i] := by
  obtain ⟨j,z,t,hj,hz,ht,_,hd,hv⟩ := p.coords_iff.mp w
  obtain ⟨hD,_,hh,_⟩ := p.local_iff.mp ⟨Y,d,M,V,w⟩
  have hr := cp.dvd_of_dvd_mul_left (dvd_trans hb hh)
  let h := D^3*M.norm*i
  have hj' := p.jump_step hj h
  obtain ⟨z',hz'⟩ := p.z_step hz h (p.jump r h)
  obtain ⟨t',ht',_⟩ := p.t_step ht h (p.jump r h)
  have h₁ := p.step_exact hb r h
  have h₂ := p.j_exact hb r j h
  have h₃ : D ∣ b*h :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self _ (by decide : 3≠0)) _) _) _
  have h₄ : b*i ∣ b*h := mul_dvd_mul (dvd_refl _) (dvd_mul_left ..)
  have hD' := ((((h₁.of_dvd h₃).pow 2).mul_left 3).add_left C).dvd_iff.mp hD
  have dv : A n C D ∣ (r+p.step h)*B n C D (r+p.step h) := ⟨_,p.tilt_eq hj'⟩
  obtain ⟨Y',hy'⟩ := base_select p.seed.data hD' dv
  obtain ⟨a,ha⟩ := (mass_congr h₁ h₂ n C D).dvd
  let d' := d+b*i*a
  let V' := p.pair (j+p.v*p.jump r h) z' t'
  have hm : massForm n C D (r+p.step h) (j+p.v*p.jump r h) = M.norm*(D^3*d') := by
    unfold d'
    unfold h at ha ⊢
    linear_combination ha+hd
  have hq := (p.proj_exact hb hr hj hz ht hz' ht' M).of_dvd h₄
  have h₅ : d ≡ d' [ZMOD b*i] := Int.modEq_iff_dvd.mpr ⟨a,by unfold d'; ring⟩
  refine ⟨Y',d',V',?_,?_,h₅⟩
  · apply row_of_equations p.seed.data hy' _ (p.pair_eq hj' hz' ht')
    rw [p.mass_eq hj',hm,mul_assoc]
  rw [hv,show p.G*(d-ell (M*p.pair j z t))+p.deriv M r*i =
      p.G*d-(p.G*ell (M*p.pair j z t)-p.projSlope M r*(54*C^4*h)) by
    unfold deriv h; ring,mul_sub p.G d']
  exact (h₅.mul_left p.G).sub hq

#print axioms deriv_unit
#print axioms displace

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

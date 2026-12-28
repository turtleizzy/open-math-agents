import Dec28SADifference

/-! A higher digit of the cubic residual is equivalent to a digit of the projected coordinates. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d Y' d' i h a b t : ℤ} {U : Vec ℤ} {M V V' : Eis}
variable (p : Params n k C D U)

theorem base_step (hb : b ∣ p.v) (ha : a ∣ b) (hh : a ∣ h)
    (w : Row n C D r Y d M V U) (w' : Row n C D (r+p.step h) Y' d' M V' U) :
    Y ≡ Y' [ZMOD a*b] := by
  have dv : a*b ∣ b*h := by rw [_root_.mul_comm a b]; exact mul_dvd_mul (dvd_refl _) hh
  have cd := p.seed.data.coprime_A
  rw [p.prod_eq] at cd
  have cp := cd.of_mul_right_right.symm.of_isCoprime_of_dvd_left hb
  apply cancel_mod ((cp.of_isCoprime_of_dvd_left ha).mul_left cp)
  obtain ⟨j,_,_,hj,_⟩ := p.coords_iff.mp w
  rw [p.base_tilt w hj,p.base_tilt w' (p.jump_step hj h)]
  have eq := ((p.j_exact hb r j h).mul_left (C^2)).sub (p.step_exact hb r h)
  exact ((((eq.of_dvd dv).pow 2).mul_left 3).add_left C)

theorem trace_step_iff (ha : a ∣ p.v) (cp : IsCoprime a r) (w : Row n C D r Y d M V U)
    (w' : Row n C D (r+p.move M i) Y' d' M V' U) :
    a ∣ i ↔ ell (M*V) ≡ ell (M*V') [ZMOD a] := by
  obtain ⟨Y₀,d₀,V₀,w₀,_,hd⟩ := p.displace w ha cp i
  obtain ⟨_,ed,_⟩ := p.row_unique w₀ w'
  rw [ed] at hd
  have he := hd.of_dvd (dvd_mul_right ..)
  have w₁ : Row n C D (r+p.move M 0) Y d M V U := by simpa [move,step] using w
  have e := p.isometry ha cp 1 w₁ w'
  rw [pow_one,Int.modEq_iff_dvd,sub_zero] at e
  rw [e]
  constructor
  · intro hh
    have x := he.sub hh
    simpa only [sub_sub_cancel] using x
  exact fun hh => he.sub hh

theorem high_iff (ha : a ∣ b) (hv : p.v=b*t) (ct : IsCoprime a t)
    (cp : IsCoprime b r) (w : Row n C D r Y d M V U) :
    a*b ∣ Y^3-n ↔ a ∣ ell (M*V) := by
  have bv : b ∣ p.v := ⟨t,hv⟩
  have av := dvd_trans ha bv
  obtain ⟨x,hx⟩ := p.steer w bv cp (E:=0) (I:=0) (by simp)
  obtain ⟨Y',d',E',I',w',he,hi⟩ := hx 0
  rw [mul_zero,add_zero] at w'
  have de := he.dvd_iff.mp (dvd_zero _)
  have di := hi.dvd_iff.mp (dvd_zero _)
  have hℓ : a ∣ ell (M*J E' I') := by
    rw [ell_J]
    exact dvd_trans ha (dvd_add (dvd_mul_of_dvd_right de _) (dvd_mul_of_dvd_right di _))
  have hy : a*b ∣ Y'^3-n := by
    rw [w'.eq,map_mul,norm_J]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    rw [sq,sq]
    exact dvd_add (mul_dvd_mul (dvd_trans ha de) de)
      (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_trans ha di) di) _)
  have ht := p.trace_step_iff av (cp.of_isCoprime_of_dvd_left ha) w w'
  constructor
  · intro h
    have hc := p.high_cancel ha hv ct cp w w' h hy
    have hm := (p.shift_row w bv cp).2.1.of_mul_right_left.of_isCoprime_of_dvd_left ha
    exact (ht.mp (hm.dvd_of_dvd_mul_left hc)).dvd_iff.mpr hℓ
  intro h
  have el : ell (M*V) ≡ ell (M*J E' I') [ZMOD a] := Int.modEq_iff_dvd.mpr (dvd_sub hℓ h)
  have hi' : a ∣ D^3*M.norm*x := dvd_mul_of_dvd_right (ht.mpr el) _
  have ey := p.base_step bv ha hi' w w'
  exact ((ey.pow 3).sub_right n).dvd_iff.mpr hy

theorem exact_support (ha : a ∣ b) (hv : p.v=b*t) (ct : IsCoprime a t)
    (cp : IsCoprime b r) (w : Row n C D r Y d M V U) (na : ¬ a ∣ 1)
    (he : d ≡ ell (M*V) [ZMOD a]) :
    b ∣ Y^3-n ∧ ¬ a*b ∣ Y^3-n := by
  obtain ⟨_,hu,hx⟩ := p.shift_row w (show b ∣ p.v from ⟨t,hv⟩) cp
  refine ⟨by rw [w.eq,map_mul]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _,?_⟩
  intro h
  have hd := he.dvd_iff.mpr ((p.high_iff ha hv ct cp w).mp h)
  have hm := hu.of_mul_right_right.of_isCoprime_of_dvd_left ha
  exact na (hm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hd 1))

#print axioms base_step
#print axioms trace_step_iff
#print axioms high_iff
#print axioms exact_support

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

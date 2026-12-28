import Dec28SAValuation

/-! A second digit of divisibility for the cubic residual forces a digit of the inner step. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d Y' d' j a b u x y t h : ℤ} {U : Vec ℤ} {M V V' : Eis}

theorem extra_digit (hb : b ≠ 0) (hx : b ∣ x) (cp : IsCoprime a y)
    (hy : a*b ∣ x*y) : a*b ∣ x := by
  obtain ⟨z,rfl⟩ := hx
  rw [_root_.mul_comm a b,mul_assoc b,mul_dvd_mul_iff_left hb] at hy
  rw [_root_.mul_comm a b,mul_dvd_mul_iff_left hb]
  exact cp.dvd_of_dvd_mul_right hy

theorem cube_digit (hb : b ≠ 0) (ha : a ∣ b) (cp : IsCoprime a (3*C^2))
    (hx : b ∣ x+C) (hy : b ∣ y+C) (hd : a*b ∣ x^3-y^3) : a*b ∣ x-y := by
  have fx : -C ≡ x [ZMOD b] := Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact hx)
  have fy : -C ≡ y [ZMOD b] := Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact hy)
  have e : 3*C^2 ≡ x^2+x*y+y^2 [ZMOD a] := by
    rw [show 3*C^2=(-C)^2+(-C)*(-C)+(-C)^2 by ring]
    exact (((fx.pow 2).add (fx.mul fy)).add (fy.pow 2)).of_dvd ha
  apply extra_digit hb (fy.symm.trans fx).dvd (cop_mod cp e)
  rw [show (x-y)*(x^2+x*y+y^2)=x^3-y^3 by ring]
  exact hd

theorem square_digit (hb : b ≠ 0) (ha : a ∣ b) (cs : IsCoprime a 6) (cc : IsCoprime a C)
    (hx : b ∣ 2*C+3*x^2) (hy : b ∣ x-y)
    (hd : a*b ∣ (C+3*x^2)-(C+3*y^2)) : a*b ∣ x-y := by
  have cp : IsCoprime a 2 := cs.of_isCoprime_of_dvd_right (by decide)
  have h : -(2*C) ≡ 3*x^2 [ZMOD a] :=
    Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add,add_comm]; exact dvd_trans ha hx)
  have cx := (cop_mod (cp.mul_right cc).neg_right h).of_mul_right_right
  rw [sq x] at cx
  have ey : x ≡ y [ZMOD a] := (Int.modEq_iff_dvd.mpr (dvd_trans ha hy)).symm
  have e : 6*x ≡ 3*(x+y) [ZMOD a] := by
    rw [show 6*x=3*(x+x) by ring]
    exact (ey.add_left x).mul_left 3
  apply extra_digit hb hy (cop_mod (cs.mul_right cx.of_mul_right_left) e)
  rw [show (x-y)*(3*(x+y))=(C+3*x^2)-(C+3*y^2) by ring]
  exact hd

namespace Params

variable (p : Params n k C D U)

theorem base_tilt (w : Row n C D r Y d M V U) (hj : p.first r j) :
    D*Y=C+3*tilt C r j ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 p.seed.data.anonzero)
  have h := w.base
  rw [show 3*r^2*B n C D r ^ 2 = 3*(r*B n C D r)^2 by ring,p.tilt_eq hj] at h
  linear_combination -h

theorem six : IsCoprime p.v 6 :=
  p.v_unit.of_mul_right_left.of_isCoprime_of_dvd_right (by decide)

theorem jump_cancel (ha : a ∣ b) (hv : p.v=b*t) (ct : IsCoprime a t)
    (hr : b ∣ C+r^2) (hj : a*b ∣ p.v*p.jump r h) : a ∣ h := by
  have hb : b ≠ 0 := left_ne_zero_of_mul (by rw [← hv]; exact p.v_ne : b*t ≠ 0)
  have av := dvd_trans ha (show b ∣ p.v from ⟨t,hv⟩)
  rw [hv,_root_.mul_comm a b,mul_assoc b,mul_dvd_mul_iff_left hb] at hj
  have d := ct.dvd_of_dvd_mul_left hj
  have hs : a ∣ p.step h := by rw [p.step_mul]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left av _) _
  have he : -6*C*h ≡ p.jump r h [ZMOD a] := by
    rw [Int.modEq_iff_dvd,show p.jump r h - -6*C*h =
        9*h*(C+r^2)+3*h*p.step h*(3*r+p.step h) by unfold jump; ring]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_trans ha hr) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs _) _)
  exact (((p.six.neg_right.mul_right p.v_C).of_isCoprime_of_dvd_left av)).dvd_of_dvd_mul_left
    (he.dvd_iff.mpr d)

theorem high_cancel (ha : a ∣ b) (hv : p.v=b*t) (ct : IsCoprime a t)
    (cp : IsCoprime b r) (w : Row n C D r Y d M V U)
    (w' : Row n C D (r+p.step h) Y' d' M V' U)
    (h₁ : a*b ∣ Y^3-n) (h₂ : a*b ∣ Y'^3-n) : a ∣ h := by
  have hb : b ≠ 0 := left_ne_zero_of_mul (by rw [← hv]; exact p.v_ne : b*t ≠ 0)
  have bv : b ∣ p.v := ⟨t,hv⟩
  have av := dvd_trans ha bv
  have hv' := (p.v_three.mul_right (p.v_C.pow_right (n:=2))).of_isCoprime_of_dvd_left av
  have cr := cop_mod cp (p.step_mod bv r h)
  obtain ⟨_,_,hx,_⟩ := p.local_iff.mp ⟨Y,d,M,V,w⟩
  have hr := cp.dvd_of_dvd_mul_left (dvd_trans bv hx)
  have hd := cube_digit hb ha hv' (p.shift_row w' bv cr).1 (p.shift_row w bv cp).1
    (by rw [show (D*Y')^3-(D*Y)^3=D^3*((Y'^3-n)-(Y^3-n)) by ring]
        exact dvd_mul_of_dvd_right (dvd_sub h₂ h₁) _)
  obtain ⟨j,z,u,hj,hz,_⟩ := p.coords_iff.mp w
  have hj' := p.jump_step hj h
  rw [p.base_tilt w' hj',p.base_tilt w hj] at hd
  have eq := ((p.j_exact bv r j h).mul_left (C^2)).sub (p.step_exact bv r h)
  have ed := eq.of_dvd (dvd_mul_right ..)
  let j' := j+p.v*p.jump r h
  let r' := r+p.step h
  have e : b ∣ 2*C+3*tilt C r' j' ^ 2 := (((ed.pow 2).mul_left 3).add_left (2*C)).dvd_iff.mp
    (p.shift_base bv hr hz)
  have ht := square_digit hb ha (p.six.of_isCoprime_of_dvd_left av)
    (p.v_C.of_isCoprime_of_dvd_left av) e ed.dvd hd
  have hs : a*b ∣ p.step h := by
    unfold step
    rw [sq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (mul_dvd_mul av bv) _) _
  apply p.jump_cancel ha hv ct hr
  apply ((p.v_C.of_isCoprime_of_dvd_left av).mul_left
    (p.v_C.of_isCoprime_of_dvd_left bv)).pow_right (n:=2) |>.dvd_of_dvd_mul_left
  rw [show C^2*(p.v*p.jump r h) = (tilt C r' j'-tilt C r j)+p.step h by unfold tilt r' j'; ring]
  exact dvd_add ht hs

#print axioms cube_digit
#print axioms square_digit
#print axioms base_tilt
#print axioms jump_cancel
#print axioms high_cancel

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra

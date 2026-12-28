import Dec27GESplit

/-! On reducing modulo the cube of a divisor of h^6+27*n^2, the
degree-seventeen argument of the quadratic split family reaches a
cube root of n. -/
namespace ThreeCubesResearch.GESplit

variable {F : Type*} [CommRing F]
variable {q n h H T u z w J : F}

def jet (q m : F) := 1+12*m*q+72*m*(m+6)*q^2

theorem add_jet (hq : q^3=0) (m : F) :
    jet q m * jet q 1 = jet q (m+1) := by
  unfold jet
  linear_combination (6048*m+864*m*(m+6)+36288*m*(m+6)*q)*hq

theorem pow_jet (hq : q^3=0) (k : ℕ) :
    (jet q 1)^k = jet q k := by
  induction k with
  | zero => simp [jet]
  | succ k ih => rw [pow_succ,ih,add_jet hq,Nat.cast_succ]

theorem lift_six (hq : q^3=0) (hh : h^6=27*n^2*(72*q-1)) :
    (h*jet q 1)^6= -27*n^2 := by
  rw [mul_pow,pow_jet hq,hh]
  norm_num [jet]
  linear_combination 27*n^2*72^3*hq

theorem recover (e : H^6= -27*n^2) (hj : 3*n*J= -H^3) (hw : 9*n*w=H^4)
    (h3 : IsUnit (3:F)) (hn : IsUnit n) :
    J^2= -3 ∧ w^3=n ∧ J*w=H := by
  have h₃ := h3.mul hn
  have h₉ : IsUnit (9*n) := by
    rw [show (9:F)=3*3 by ring]
    exact (h3.mul h3).mul hn
  refine ⟨?_,?_,?_⟩
  · apply (h₃.pow 2).mul_left_cancel
    rw [←mul_pow,hj]
    linear_combination e
  · apply (h₉.pow 3).mul_left_cancel
    rw [←mul_pow,hw]
    linear_combination (H^6-27*n^2)*e
  · apply (h₃.mul h₉).mul_left_cancel
    rw [mul_mul_mul_comm,hj,hw]
    linear_combination -H*e

theorem cube (u : F) (hq : q^3=0) (hh : h^6=27*n^2*(72*q-1))
    (ht : 27*n*T= -18*n*u*h*jet q 1-3*u^2*h^3*jet q 3-2*h^5*jet q 5)
    (he : eqn n u z T=0) (h2 : IsUnit (2:F)) (h3 : IsUnit (3:F))
    (hn : IsUnit n) (hp : IsUnit (n-u^3)) : z^3=n := by
  let H := h*jet q 1
  have e : H^6= -27*n^2 := lift_six hq hh
  have h₉ : IsUnit (9*n) := by
    rw [show (9:F)=3*3 by ring]
    exact (h3.mul h3).mul hn
  obtain ⟨J,hj⟩ := (show 3*n ∣ -H^3 from (h3.mul hn).dvd)
  obtain ⟨w,hw⟩ := (show 9*n ∣ H^4 from h₉.dvd)
  obtain ⟨hj₂,hw₃,hjw⟩ := recover e hj.symm hw.symm h3 hn
  have hT : 27*n*T= -18*n*u*H-3*u^2*H^3-2*H^5 := by
    dsimp [H]
    rw [mul_pow h _ 3,mul_pow h _ 5,pow_jet hq,pow_jet hq]
    norm_num
    linear_combination ht
  have hT' : 3*T=J*(u^2-2*u*w-2*w^2) := by
    apply h₉.mul_left_cancel
    linear_combination hT + 3*u^2*hj + 18*n*(u+w)*hjw - 2*H*hw
  have er := h3.mul_left_cancel (show 3*eqn n u w T=3*0 by
    rw [mul_zero]
    exact split_lift u hw₃ hj₂ hT')
  have ez : z=w := by
    apply ((h2.pow 2).mul hp).mul_left_cancel
    unfold eqn at he er
    linear_combination he-er
  rw [ez,hw₃]

#print axioms add_jet
#print axioms pow_jet
#print axioms lift_six
#print axioms recover
#print axioms cube
end ThreeCubesResearch.GESplit

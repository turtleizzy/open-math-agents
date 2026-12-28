import Dec28XSTriScalar

/-! For the two remaining admissible classes use an opposite displacement
from two equal units, and a third fixed integer. -/
namespace ThreeCubesResearch.XS.Tri

theorem shift_value {b u : ℤ} {t : ℤ_[3]} {r d : ℕ} (hb : |b|≤1)
    (hr : 0<r) (hu : 2*|u|<3^d) (e : (3:ℤ_[3])^d∣t-(u:ℤ_[3])) :
    (digits (b+3^r*t)).val (r+d)=b+3^r*u := by
  apply Ternary.val_eq
  · have p := pow_le_pow_right₀ (by decide : (1:ℤ)≤3) hr
    norm_num at p
    have q := abs_add_le b ((3:ℤ)^r*u)
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<3^r)] at q
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left (show 2*|u|≤3^d-1 by omega)
      (pow_nonneg (by decide : (0:ℤ)≤3) r)]
  · rw [digits_limit,pow_add]
    push_cast
    obtain ⟨v,hv⟩ := e
    exact ⟨v,by linear_combination (3:ℤ_[3])^r*hv⟩

theorem twin_tail {n b z v : ℤ} {r : ℕ} (hb : b=1 ∨ b= -1)
    (hz : 2*|z|<3^(2*r+2)) (hr : 0<r)
    (e : n=2*b^3+z^3+3^(2*r+1)*v) (root : 9∣v-2*b) :
    Strong n (2*r+2) (r+1) := by
  obtain ⟨t,ht⟩ := square_three hb root
  have pb : |b|≤1 := by rw [abs_le]; omega
  refine ⟨digits (b+3^r*t),digits (b+3^r*(-t)),digits z,?_⟩
  intro j hj
  rw [unchanged hz hj]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r≤j)
  let u := (digits t).val d
  have pu : 2*|u|<3^d := (digits t).centered _
  have eu : (3:ℤ_[3])^d∣t-(u:ℤ_[3]) := digits_error _ _
  have en : (3:ℤ_[3])^d∣-t-((-u:ℤ):ℤ_[3]) := by
    rw [Int.cast_neg,←neg_sub']
    exact dvd_neg.mpr eu
  rw [shift_value pb hr pu eu,shift_value pb hr (by rw [abs_neg]; exact pu) en,e]
  have ds : (3:ℤ)^d∣2*b*u^2-v := by
    apply cast_dvd.mp
    push_cast
    rw [←ht]
    obtain ⟨a,ha⟩ := eu
    exact ⟨-2*b*(u+t)*a,by linear_combination -2*(b:ℤ_[3])*(u+t)*ha⟩
  rw [show r+d+(r+1)=2*r+1+d by omega,pow_add _ _ d]
  convert! mul_dvd_mul_left ((3:ℤ)^(2*r+1)) ds using 1
  rw [pow_succ _ (2*r),Nat.mul_comm 2 r,pow_mul]
  ring

theorem triple_unit {n b : ℤ} (hb : b=1 ∨ b= -1) (root : 9∣n-3*b)
    {r : ℕ} (hr : 0<r) : Strong n (2*r+2) (r+1) := by
  have g : (9:ℤ)∣n-2*b^3-b := by rcases hb with rfl|rfl <;> norm_num at * <;> omega
  obtain ⟨z,v,hz,e,s⟩ := prescribed (2*b) hb g (k:=2*r+1) (by omega)
  refine twin_tail hb hz hr ?_ s
  linear_combination e

#print axioms shift_value
#print axioms twin_tail
#print axioms triple_unit
end ThreeCubesResearch.XS.Tri

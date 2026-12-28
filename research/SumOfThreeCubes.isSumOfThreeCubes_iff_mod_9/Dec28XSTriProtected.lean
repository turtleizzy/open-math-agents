import Dec28XSTriScalar

/-! Centered coordinates of a ternary square branch with a large common shift. -/
namespace ThreeCubesResearch.XS.Tri

open Polynomial

theorem square_branch {b v : ℤ} (hb : ¬3∣b) (root : 3∣v-2*b) :
    ∃ t : ℤ_[3], 2*(b:ℤ_[3])*t^2=v ∧
      ∀ j : ℕ, 0<j → 3∣(digits t).val j-1 := by
  let f : ℤ[X] := C (2*b)*X^2-C v
  have e : f.eval 1=2*b-v := by simp [f]
  have d : f.derivative.eval 1=4*b := by
    simp [f,derivative_mul,derivative_pow]
    ring
  obtain ⟨t,ht,et⟩ := PairSumFibers.hensel_simple (p:=3) f 1
    (by rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num; omega)
    (by rw [d,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num; omega)
  refine ⟨t,sub_eq_zero.mp (by simpa [f,map_ofNat] using ht),?_⟩
  intro j hj
  obtain ⟨s,hs⟩ := digits_error t j
  have u := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) hs
  simp only [map_sub,map_mul,map_pow,map_intCast,map_ofNat,et,
    show (3:ZMod 3)=0 by decide,zero_pow hj.ne',zero_mul,sub_eq_zero] at u
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by rw [Int.cast_sub,u,sub_self])

theorem square_residue {b v : ℤ} {t : ℤ_[3]} (h : 2*(b:ℤ_[3])*t^2=v) (j : ℕ) :
    (3:ℤ)^j ∣ 2*b*(digits t).val j^2-v := by
  apply cast_dvd.mp
  push_cast
  rw [←h]
  obtain ⟨s,hs⟩ := digits_error t j
  exact ⟨-2*b*((digits t).val j+t)*s,by
    linear_combination -2*(b:ℤ_[3])*((digits t).val j+t)*hs⟩

theorem gap_mono (x : Ternary) {l j : ℕ} (le : l≤j) :
    (3:ℤ)^l-2*|x.val l| ≤ 3^j-2*|x.val j| := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply ih.trans
    have e := abs_add_le (x.val i) ((3:ℤ)^i*x.step i)
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<3^i)] at e
    have := mul_le_mul_of_nonneg_left (x.short i) (by positivity : (0:ℤ)≤3^i)
    rw [x.next,pow_succ]
    omega

theorem shifted {b u : ℤ} {t : ℤ_[3]} {r d : ℕ}
    (bound : 2*|b|<3^r*(3^d-2*|u|)) (e : (3:ℤ_[3])^d∣t-(u:ℤ_[3])) :
    (digits (b+3^r*t)).val (r+d)=b+3^r*u := by
  apply Ternary.val_eq
  · have q := abs_add_le b ((3:ℤ)^r*u)
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<3^r)] at q
    rw [pow_add]
    nlinarith only [q,bound]
  · rw [digits_limit,pow_add]
    push_cast
    obtain ⟨v,hv⟩ := e
    exact ⟨v,by linear_combination (3:ℤ_[3])^r*hv⟩

theorem protected_tail {n b z v : ℤ} {t : ℤ_[3]} {r l : ℕ}
    (ht : 2*(b:ℤ_[3])*t^2=v) (hz : 2*|z|<3^(r+l))
    (small : 2*|b|<3^r*(3^l-2*|(digits t).val l|))
    (e : n=2*b^3+z^3+3^(2*r+1)*v) : Strong n (r+l) (r+1) := by
  refine ⟨digits (b+3^r*t),digits (b+3^r*(-t)),digits z,?_⟩
  intro j hj
  rw [unchanged hz hj]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r≤j)
  let u := (digits t).val d
  have pu : 2*|b|<3^r*(3^d-2*|u|) := small.trans_le
    (mul_le_mul_of_nonneg_left (gap_mono _ (by omega : l≤d)) (by positivity))
  have eu : (3:ℤ_[3])^d∣t-(u:ℤ_[3]) := digits_error _ _
  have en : (3:ℤ_[3])^d∣-t-((-u:ℤ):ℤ_[3]) := by
    rw [Int.cast_neg,←neg_sub']
    exact dvd_neg.mpr eu
  rw [shifted pu eu,shifted (by rw [abs_neg]; exact pu) en,e]
  have ds : (3:ℤ)^d∣2*b*u^2-v := square_residue ht d
  rw [show r+d+(r+1)=2*r+1+d by omega,pow_add _ _ d]
  convert! mul_dvd_mul_left ((3:ℤ)^(2*r+1)) ds using 1
  rw [pow_succ _ (2*r),Nat.mul_comm 2 r,pow_mul]
  ring

#print axioms square_branch
#print axioms protected_tail
end ThreeCubesResearch.XS.Tri

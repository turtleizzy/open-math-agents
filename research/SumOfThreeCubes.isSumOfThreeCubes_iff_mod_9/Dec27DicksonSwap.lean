import Dec27DicksonSchur
import Dec27DicksonWindow

/-! Transfer one divisor from the first to a side factor and another back.
Their ratio can meet simultaneous finite and real conditions. -/

namespace ThreeCubesResearch.Dickson
open Filter GUCone.Approx

structure Swap (n l m H a r p : ℤ) : Prop where
  pos : 0 < p
  non : r ≠ 0
  outside : IsCoprime (m*H) (r*p)
  internal : IsCoprime r p
  congr : r ≡ a*p [ZMOD m]
  root : Root n r
  side : ∃ y : ℤ, p ∣ B n l y

variable {n l t₀ m H a r p : ℤ}

theorem Swap.neg (s : Swap n l m H (-a) r p) : Swap n l m H a (-r) p := by
  exact ⟨s.pos,neg_ne_zero.mpr s.non,by rw [neg_mul];exact s.outside.neg_right,
    s.internal.neg_left,by simpa using s.congr.neg,s.root.neg,s.side⟩

theorem Chart.swap_pos (c : Chart n l t₀) (nm : m≠0) (m3 : 3∣m) (nh : H≠0)
    (ca : IsCoprime m a) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∃ r p : ℤ, Swap n l m H a r p ∧ u < (r:ℝ)/p ∧ (r:ℝ)/p < v := by
  let b : ℝ := min v (⌊u⌋+1)
  have ub : u < b := lt_min hv (Int.lt_floor_add_one _)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (window_all n nm m3 nh hu ub)
  obtain ⟨p,pp,gp,ep⟩ := c.primeB (k+(m*H).natAbs)
  have cp : IsCoprime (m*H) (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,
      pp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (mul_ne_zero nm nh)) (by omega)
  have hp : 0<(p:ℝ) := by exact_mod_cast pp.pos
  obtain ⟨r,lr,ur,rt,er,cr⟩ := hk p (by omega) (a*p) (ca.mul_right cp.of_mul_left_left)
  have low := (lt_div_iff₀ hp).mpr lr
  have top := (div_lt_iff₀ hp).mpr ur
  have nr : r≠0 := by rintro rfl;rw [Int.cast_zero] at lr;exact (mul_pos hu hp).not_ge lr.le
  have cc : IsCoprime r (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,
      pp.coprime_iff_not_dvd]
    intro hd
    obtain ⟨j,hj⟩ := Int.natCast_dvd.mpr hd
    have e : (r:ℝ)/(p:ℝ)=j := by
      rw [hj,Int.cast_mul,Int.cast_natCast]
      exact mul_div_cancel_left₀ _ hp.ne'
    have e₁ : (⌊u⌋:ℝ) < j := (Int.floor_le u).trans_lt (low.trans_eq e)
    have e₂ : (j:ℝ) < (⌊u⌋:ℝ)+1 := e.symm.trans_lt (top.trans_le (min_le_right ..))
    have h₁ : ⌊u⌋ < j := by exact_mod_cast e₁
    have h₂ : j < ⌊u⌋+1 := by exact_mod_cast e₂
    omega
  have cm := coprime_mod er (ca.mul_right cp.of_mul_left_left)
  refine ⟨r,p,⟨by exact_mod_cast pp.pos,nr,(cm.mul_left cr).mul_right cp,cc,er,rt,ep⟩,?_⟩
  push_cast
  exact ⟨low,top.trans_le (min_le_left ..)⟩

theorem Chart.swap (c : Chart n l t₀) (nm : m≠0) (m3 : 3∣m) (nh : H≠0)
    (ca : IsCoprime m a) {u v : ℝ} (hv : u < v) :
    ∃ r p : ℤ, Swap n l m H a r p ∧ u < (r:ℝ)/p ∧ (r:ℝ)/p < v := by
  by_cases h : 0 < v
  · obtain ⟨w,hw,gw⟩ := exists_between (max_lt hv h)
    obtain ⟨r,p,s,h₁,h₂⟩ := c.swap_pos nm m3 nh ca (max_lt_iff.mp hw).2 gw
    exact ⟨r,p,s,((max_lt_iff.mp hw).1.trans h₁),h₂⟩
  obtain ⟨w,hw,gw⟩ := exists_between (neg_lt_neg hv)
  obtain ⟨r,p,s,h₁,h₂⟩ := c.swap_pos nm m3 nh ca.neg_right (by linarith : 0<w) gw
  refine ⟨-r,p,s.neg,?_⟩
  rw [Int.cast_neg,neg_div]
  constructor <;> linarith

#print axioms Chart.swap
end ThreeCubesResearch.Dickson

import Dec30QCLineGap

/-! Every pair of cubic residue classes occurs at a shift away from three specified points. -/
namespace ThreeCubesResearch.QC

namespace Line
open Polynomial

variable {p m : ℕ} [Fact p.Prime]

theorem large_char (hp : 43≤p) : (82880 : ZMod p) ≠ 0 := by
  intro h
  have d : p ∣ 82880 := (ZMod.natCast_eq_zero_iff 82880 p).mp (by simpa using h)
  rw [show 82880 = 2^6*5*7*37 by decide] at d
  have a : p.Prime := Fact.out
  have small (w : ℕ) (hw : 0<w) (hs : w<43) (hd : p ∣ w) : False :=
    (Nat.not_le.mpr (lt_of_lt_of_le hs hp)) (Nat.le_of_dvd hw hd)
  rcases a.dvd_mul.mp d with d|d
  · rcases a.dvd_mul.mp d with d|d
    · rcases a.dvd_mul.mp d with d|d
      · exact small 2 (by decide) (by decide) (a.dvd_of_dvd_pow d)
      · exact small 5 (by decide) (by decide) d
    · exact small 7 (by decide) (by decide) d
  · exact small 37 (by decide) (by decide) d

theorem outside (h : p-1=3*m) {u x : ZMod p} (hu : u^3=1) (hx : x≠0)
    (hne : x^m ≠ u) : x^(2*m)+u*x^m+u^2=0 := by
  have e : (x^m)^3=1 := by
    rw [←pow_mul,mul_comm m,←h,ZMod.pow_card_sub_one_eq_one hx]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [pow_mul']
  linear_combination e - hu

theorem shift (hp : 43≤p) (h : p-1=3*m) {u v : ZMod p} (hu : u^3=1) (hv : v^3=1) :
    ∃ x : ZMod p, x ≠ 0 ∧ x+1 ≠ 0 ∧ x^2+x+1 ≠ 0 ∧ x^m=u ∧ (x+1)^m=v := by
  have hm : 7≤m := by omega
  have nz : u ≠ 0 := by intro hh; rw [hh] at hu; simp at hu
  by_contra miss
  have van (x : ZMod p) (hx : x≠0) :
      eval x (windows m u v * avoid p)=0 := by
    have e : eval x (avoid p)=(x+1)*(x^2+x+1) := by
      simp only [avoid,eval_add,eval_mul,eval_X,eval_pow,eval_one,eval_C]
      ring
    rw [eval_mul,e]
    by_cases a : x+1=0
    · rw [a,zero_mul,mul_zero]
    by_cases b : x^2+x+1=0
    · rw [b,mul_zero,mul_zero]
    simp only [windows,charpoly,eval_mul,eval_add,eval_pow,eval_X,eval_one,eval_C]
    by_cases c : x^m=u
    · have d : (x+1)^m≠v := fun d => miss ⟨x,hx,a,b,c,d⟩
      rw [outside h hv a d,zero_mul,zero_mul]
    · rw [outside h hu hx c,mul_zero,zero_mul]
  have ec (j : ℕ) (hj : 0<j) (hj' : j≤3) :
      span4 (comb (low p m) (mid m v) (high m u)) j=0 := by
    apply mul_left_cancel₀ nz
    rw [←combined _ _ hj (by omega),mul_zero]
    exact gap van (by omega) (by omega) (lt_of_le_of_lt (full_degree u v) (by omega))
  have e := moment _ _ _ (low_eq h hm) (mid_eq h hm v) (high_eq h hm u)
      (ec 1 (by decide) (by decide)) (ec 2 (by decide) (by decide)) (ec 3 (by decide) (by decide))
  exact large_char hp (by simpa [low] using e)

#print axioms shift

end Line

end ThreeCubesResearch.QC

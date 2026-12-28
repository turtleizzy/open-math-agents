import Dec27GEWeighted
import Dec27GEQuarticSquare
import Mathlib.Tactic.IntervalCases

/-! On each integral quartic row, the Mordell ordinate has no rational
preimage under doubling if the level has absolute value at least three. -/

namespace ThreeCubesResearch.Dec27GE.Weighted
open Polynomial

variable {n u v M j : ℤ}

def Double (u M : ℤ) (t : ℚ) : Prop :=
  t^4-2*(M:ℚ)*t^3+18*(u:ℚ)*t^2-27*(u:ℚ)^2=0

private theorem integer {t : ℚ} (h : Double u M t) :
    ∃ a : ℤ, a^4-2*M*a^3+18*u*a^2-27*u^2=0 := by
  let f : ℤ[X] := X^4-C (2*M)*X^3+C (18*u)*X^2-C (27*u^2)
  have e : aeval t f=0 := by
    simp only [f,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C]
    unfold Double at h
    norm_num
    exact h
  obtain ⟨a,rfl,_⟩ := exists_integer_of_is_root_of_monic
    (show f.Monic by dsimp [f]; monicity!) e
  unfold Double at h
  norm_num at h
  exact ⟨a,by exact_mod_cast h⟩

private theorem close (h : n^2≤6) : n^2≤4 := by
  have lo : -2≤n := by by_contra! e; nlinarith
  have hi : n≤2 := by by_contra! e; nlinarith
  nlinarith

private theorem low (hu : u≠0) : u≤u^2 ∧ -u≤u^2 := by
  rcases lt_or_gt_of_ne hu with h|h
  · have h' : u≤ -1 := by omega
    constructor <;> nlinarith
  · have h' : 1≤u := by omega
    constructor <;> nlinarith

private theorem positive (hu : u≠0) (e : M=n^2*u^2+3*v^2)
    (h : j^4-2*M*j^3+18*u*j^2-27*u^2=0) (hj : 0<j) : n^2≤4 := by
  have hd : j^2 ∣ 27*u^2 := ⟨j^2-2*M*j+18*u,by linear_combination -h⟩
  have hd' : j^2 ∣ (9*u)^2 := by
    rw [show (9*u)^2=27*u^2*3 by ring]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨a,ha⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp hd'
  obtain ⟨b,hb⟩ := hd
  have ea : a^2=3*b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hj.ne')
    linear_combination 3*hb-(j*a+9*u)*ha
  obtain ⟨c,hc⟩ := Int.prime_three.dvd_of_dvd_pow (n:=2) (show 3∣a^2 from ⟨b,ea⟩)
  have dj : j∣3*u := by
    rw [hc] at ha
    exact ⟨c,by linarith⟩
  have le : j ≤ 3*u^2 := by
    rcases lt_or_gt_of_ne hu with h'|h'
    · have := Int.le_of_dvd (by omega : 0< -(3*u)) (dvd_neg.mpr dj)
      linarith [(low hu).2]
    · have := Int.le_of_dvd (by omega : 0<3*u) dj
      linarith [(low hu).1]
  have lm : M≤2*j := by
    apply le_of_mul_le_mul_left _ (show 0<j^3 from pow_pos hj 3)
    nlinarith [sq_nonneg (j^2-3*u)]
  apply close
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hu)
  nlinarith [sq_nonneg v]

private theorem negative (hu : u≠0) (e : M=n^2*u^2+3*v^2)
    (h : j^4-2*M*j^3+18*u*j^2-27*u^2=0) (hj : j≤ -2) : n^2≤4 := by
  let b := -j
  have lb : 2≤b := by dsimp [b];omega
  have bp : 0<b := by omega
  have lb3 : 8≤b^3 := by
    have := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) lb 3
    norm_num at this
    exact this
  have eq : b^4+2*M*b^3+18*u*b^2-27*u^2=0 := by
    dsimp [b]
    linear_combination h
  have ub : 2*b^2≤b^3 := by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr lb)]
  have e1 : 27*8*u^2≤27*u^2*b^3 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr lb3)]
  have e2 : -18*u*b^2≤9*u^2*b^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (low hu).2 (sq_nonneg b),
      mul_le_mul_of_nonneg_left ub (sq_nonneg u)]
  have lt : M<7*u^2 := by
    apply lt_of_mul_lt_mul_left _ (pow_pos bp 3).le
    nlinarith [sq_nonneg (b^2),mul_pos (sq_pos_of_ne_zero hu) (pow_pos bp 3)]
  have h6 : n^2<7 := by
    apply lt_of_mul_lt_mul_right _ (sq_pos_of_ne_zero hu).le
    nlinarith [sq_nonneg v]
  exact close (by omega)

private theorem minus_one (hu : u≠0) (e : M=n^2*u^2+3*v^2)
    (h : 1+2*M+18*u-27*u^2=0) : n^2≤4 := by
  have h25 : n^2<25 := by
    apply lt_of_mul_lt_mul_right _ (sq_pos_of_ne_zero hu).le
    nlinarith [sq_nonneg v,(low hu).2]
  have h1 : -4≤n := by by_contra! e; nlinarith
  have h2 : n≤4 := by by_contra! e; nlinarith
  have nh : n^2≠9 := by intro hn; rw [hn] at e; omega
  have nh' : n^2≠16 := by
    intro hn
    rw [hn] at e
    have q : 5*u^2+18*u+1+6*v^2=0 := by linarith
    have lu : -3≤u := by by_contra! e; nlinarith [sq_nonneg v]
    have uu : u≤ -1 := by by_contra! e; nlinarith [sq_nonneg v]
    have lv : -1≤v := by by_contra! e; nlinarith [sq_nonneg (5*u+9)]
    have uv : v≤1 := by by_contra! e; nlinarith [sq_nonneg (5*u+9)]
    interval_cases u <;> interval_cases v <;> norm_num at q
  interval_cases n <;> norm_num at *

theorem no_double {t : ℚ} (hu : u≠0) (e : M=n^2*u^2+3*v^2)
    (h : Double u M t) : n^2≤4 := by
  obtain ⟨j,hj⟩ := integer h
  by_cases hp : 0<j
  · exact positive hu e hj hp
  by_cases hm : j≤ -2
  · exact negative hu e hj hm
  have h1 : j= -1 := by
    by_contra h'
    have hz : j=0 := by omega
    rw [hz] at hj
    nlinarith [sq_pos_of_ne_zero hu]
  rw [h1] at hj
  exact minus_one hu e (by linarith)

theorem davenport {H r : ℚ} (hu : u≠0) (e : M=n^2*u^2+3*v^2)
    (hM : (M:ℚ)=4*H*(8*r^2-4*r-1)) (hU : (u:ℚ)=H^2*(8*r+1)) : n^2≤4 := by
  apply no_double (t:=-3*H) hu e
  unfold Double
  rw [hM,hU]
  ring

#print axioms no_double
#print axioms davenport

end ThreeCubesResearch.Dec27GE.Weighted

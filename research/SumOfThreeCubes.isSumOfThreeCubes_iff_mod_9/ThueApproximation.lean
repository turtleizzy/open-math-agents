import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Neighboring rational endpoints certify a long range of denominators
at once for a binomial Thue equation. Endpoint signs are tested by cubes. -/

namespace ThreeCubesResearch.ThueApproximation

/-- If the small-denominator endpoint is on the left, any sufficiently close
fraction with intermediate denominator must equal that endpoint. -/
private theorem neighbor {p q r s x y : ℤ} {α : ℝ}
    (hq : 0<q) (hqy : q≤y) (hys : y<s) (det : q*r-p*s=1)
    (left : (p:ℝ)≤α*q) (right : α*s≤(r:ℝ))
    (close : 2*(y:ℝ)*|(x:ℝ)-α*y|<1) : q*x=p*y := by
  let a := q*x-p*y
  let b := r*y-s*x
  let e := (x:ℝ)-α*y
  let l := α*q-p
  let u := (r:ℝ)-α*s
  have hy : 0<y := lt_of_lt_of_le hq hqy
  have hs : 0<s := lt_trans hy hys
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have yr : (0:ℝ)<y := by exact_mod_cast hy
  have sr : (0:ℝ)<s := by exact_mod_cast hs
  have qy : (q:ℝ)≤y := by exact_mod_cast hqy
  have ll : 0≤l := sub_nonneg.mpr left
  have uu : 0≤u := sub_nonneg.mpr right
  have det' : (q:ℝ)*r-p*s=1 := by exact_mod_cast det
  have dot : (s:ℝ)*l+q*u=1 := by dsimp [l,u]; linear_combination det'
  have cross : (s:ℝ)*e= -(b:ℝ)+(y:ℝ)*u := by simp only [b,e,u,Int.cast_sub,Int.cast_mul]; ring
  have near : (q:ℝ)*e=(a:ℝ)-(y:ℝ)*l := by simp only [a,e,l,Int.cast_sub,Int.cast_mul]; ring
  have gap : s*a+q*b=y := by dsimp [a,b]; linear_combination y*det
  change 2*(y:ℝ)*|e|<1 at close
  by_contra ne
  have an : a≠0 := sub_ne_zero.mpr ne
  rcases lt_or_gt_of_ne an with am|ap
  · have am' : (a:ℝ)≤-1 := by exact_mod_cast (show a≤ -1 by omega)
    have neg : -(q:ℝ)*e≥1 := by nlinarith only [near,am',mul_nonneg yr.le ll]
    have er : -e≤|e| := neg_le_abs _
    nlinarith only [neg,close,mul_le_mul_of_nonneg_left er qr.le,
      mul_nonneg (show 0≤2*(y:ℝ)-q by linarith) (abs_nonneg e)]
  have one : 1≤a := by omega
  have bm : b≤ -1 := by
    by_contra! hn
    have : 0≤b := by omega
    have sa : s≤s*a := by simpa using mul_le_mul_of_nonneg_left one hs.le
    nlinarith only [gap,sa,mul_nonneg hq.le this,hys]
  have bm' : (b:ℝ)≤ -1 := by exact_mod_cast bm
  have ap' : (1:ℝ)≤a := by exact_mod_cast one
  by_cases small : (s:ℝ)≤2*y
  · have eb : (s:ℝ)*e≥1 := by nlinarith only [cross,bm',mul_nonneg yr.le uu]
    have er : e≤|e| := le_abs_self _
    nlinarith only [eb,close,mul_le_mul_of_nonneg_left er sr.le,
      mul_nonneg (sub_nonneg.mpr small) (abs_nonneg e)]
  have el : 2*(y:ℝ)*l≤1 := by
    nlinarith only [dot,mul_nonneg qr.le uu,mul_nonneg (sub_nonneg.mpr (le_of_not_ge small)) ll]
  have er : e≤|e| := le_abs_self _
  nlinarith only [near,el,ap',close,mul_le_mul_of_nonneg_left er qr.le,
    mul_nonneg (sub_nonneg.mpr qy) (abs_nonneg e)]

theorem close_to_root {m x y : ℤ} {α : ℝ} (hm : 1≤m) (ha : 1≤α) (hc : α^3=m)
    (hy : 229≤y) (h : |x^3-m*y^3|=114) : 2*(y:ℝ)*|(x:ℝ)-α*y|<1 := by
  have y0 : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have m1 : (1:ℝ)≤m := by exact_mod_cast hm
  have hh : |(x:ℝ)^3-m*(y:ℝ)^3|=114 := by exact_mod_cast h
  have y229 : (229:ℝ)≤y := by exact_mod_cast hy
  have x0 : 0≤(x:ℝ) := by
    by_contra! xn
    have low := neg_abs_le ((x:ℝ)^3-m*y^3)
    rw [hh] at low
    have high : (114:ℝ)<(y:ℝ)^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤229) y229 3]
    nlinarith only [low,high,mul_nonneg (sub_nonneg.mpr m1) (pow_nonneg y0.le 3),mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x:ℝ)) xn.le]
  let V := (x:ℝ)^2+x*(α*y)+(α*y)^2
  have Vmin : (y:ℝ)^2≤V := by
    have ypos : (y:ℝ)≤α*y := by simpa using mul_le_mul_of_nonneg_right ha y0.le
    dsimp [V]
    nlinarith only [sq_nonneg (x:ℝ),mul_nonneg x0 (le_trans y0.le ypos),pow_le_pow_left₀ y0.le ypos 2]
  have id : ((x:ℝ)-α*y)*V=x^3-m*(y:ℝ)^3 := by dsimp [V]; linear_combination -(y:ℝ)^3*hc
  have absid := congrArg abs id
  rw [abs_mul,abs_of_nonneg ((sq_nonneg _).trans Vmin),hh] at absid
  have small : abs ((x:ℝ)-α*y)*(y:ℝ)^2≤114 := by
    rw [←absid]; exact mul_le_mul_of_nonneg_left Vmin (abs_nonneg _)
  by_contra! bad
  nlinarith only [small,mul_le_mul_of_nonneg_right bad y0.le,y229]


abbrev Point := ℤ × ℤ

def form (m : ℤ) (u : Point) : ℤ := u.1^3-m*u.2^3

def band (m : ℤ) (v w : Point) : Bool := decide (
  0<v.2 ∧ v.2≤w.2 ∧ (v.2<229 ∨ |form m v|≠114) ∧
  ((v.2*w.1-v.1*w.2=1 ∧ form m v<0 ∧ 0<form m w) ∨
   (v.2*w.1-v.1*w.2= -1 ∧ 0<form m v ∧ form m w<0)))

def check (m limit : ℤ) (v : Point) : List Point → Bool
  | [] => decide (limit<v.2)
  | w::tail => band m v w && check m limit w tail

private theorem scale_one {t k : ℤ} (ht : 0<t) (h : |t^3*k|=114) : t=1 := by
  have ht0 : 0≤t^3 := by positivity
  rw [abs_mul,abs_of_nonneg ht0] at h
  have hnk : k≠0 := by rintro rfl; simp at h
  have pos : 1≤|k| := by have := abs_pos.mpr hnk; omega
  have le : t^3≤114 := by
    rw [←h]
    simpa using mul_le_mul_of_nonneg_left pos ht0
  have t4 : t≤4 := by
    by_contra! e
    have := pow_le_pow_left₀ (by decide : (0:ℤ)≤5) e 3
    omega
  interval_cases t <;> norm_num at h ⊢ <;> omega

private theorem same_point {m p q r s x y : ℤ} (hq : 0<q) (hy : 0<y)
    (de : q*r-p*s=1) (near : q*x=p*y) (sol : |x^3-m*y^3|=114) : x=p ∧ y=q := by
  let t := r*y-s*x
  have yq : q*t=y := by dsimp [t]; linear_combination y*de-s*near
  have xp : p*t=x := by dsimp [t]; linear_combination x*de-r*near
  have ht : 0<t := pos_of_mul_pos_right (yq ▸ hy) hq.le
  have hform : t^3*(p^3-m*q^3)=x^3-m*y^3 := by rw [←yq,←xp]; ring
  have h1 := scale_one ht (hform ▸ sol)
  simp [h1] at yq xp
  exact ⟨xp.symm,yq.symm⟩

private theorem band_sound {m x y : ℤ} {v w : Point} {α : ℝ}
    (hy : 229≤y) (hc : α^3=m) (small : v.2≤y) (large : y<w.2)
    (close : 2*(y:ℝ)*|(x:ℝ)-α*y|<1) (sol : |x^3-m*y^3|=114)
    (ok : band m v w=true) : False := by
  obtain ⟨p,q⟩ := v
  obtain ⟨r,s⟩ := w
  unfold band at ok
  replace ok := of_decide_eq_true ok
  dsimp only [form] at ok
  change q≤y at small
  change y<s at large
  obtain ⟨hq,_,good,orient⟩ := ok
  have left {u h : ℤ} (hx : u^3-m*h^3<0) : (u:ℝ)≤α*h := by
    apply (Odd.pow_le_pow (show Odd 3 by decide)).mp
    rw [mul_pow,hc]
    exact_mod_cast (show u^3≤m*h^3 by omega)
  have right {u h : ℤ} (hx : 0<u^3-m*h^3) : α*h≤(u:ℝ) := by
    apply (Odd.pow_le_pow (show Odd 3 by decide)).mp
    rw [mul_pow,hc]
    exact_mod_cast (show m*h^3≤u^3 by omega)
  have exactPoint : x=p ∧ y=q := by
    rcases orient with ⟨det,vl,wr⟩|⟨det,vr,wl⟩
    · exact same_point hq (by omega) det (neighbor hq small large det (left vl) (right wr) close) sol
    · have flip : q*(-r)-(-p)*s=1 := by linear_combination -det
      have qx := neighbor (x:=-x) (α:=-α) hq small large flip
        (by push_cast; linarith only [right vr]) (by push_cast; linarith only [left wl])
        (by
          have eqn : ((-x:ℤ):ℝ)-(-α)*y= -((x:ℝ)-α*y) := by push_cast; ring
          rw [eqn,abs_neg]; exact close)
      have flipSol : |(-x)^3-(-m)*y^3|=114 := by
        rw [show (-x)^3-(-m)*y^3= -(x^3-m*y^3) by ring,abs_neg]; exact sol
      obtain ⟨X,Y⟩ := same_point hq (by omega) flip qx flipSol
      exact ⟨by omega,Y⟩
  rcases exactPoint with ⟨rfl,rfl⟩
  rcases good with low|ne
  · omega
  · exact ne sol

theorem no_large_solution {m limit x y : ℤ} (hm : 1≤m) (hy : 229≤y) (hlim : y≤limit)
    (first : Point) (tail : List Point) (hs : first.2≤y)
    (ok : check m limit first tail=true) : |x^3-m*y^3|≠114 := by
  intro sol
  let α := (m:ℝ)^((3:ℝ)⁻¹)
  have hc : α^3=m := Real.rpow_inv_natCast_pow (by exact_mod_cast (show 0≤m by omega))
    (by decide : (3:ℕ)≠0)
  have ha : 1≤α := by
    apply (Odd.pow_le_pow (show Odd 3 by decide)).mp
    rw [one_pow,hc]; exact_mod_cast hm
  have close := close_to_root hm ha hc hy sol
  induction tail generalizing first with
  | nil => simp only [check,decide_eq_true_eq] at ok; omega
  | cons w tail ih =>
    simp only [check,Bool.and_eq_true] at ok
    by_cases h : w.2≤y
    · exact ih w h ok.2
    · exact band_sound hy hc hs (lt_of_not_ge h) close sol ok.1

end ThreeCubesResearch.ThueApproximation

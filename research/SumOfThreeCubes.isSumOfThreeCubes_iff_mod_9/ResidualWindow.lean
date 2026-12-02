import ThueApproximation
import CubeFreeResidual

/-! A positive cube-free coefficient and an interval of third-denominator
scales can be excluded by finite arithmetic in the kernel. -/

namespace ThreeCubesResearch.ResidualWindow
open ThueApproximation CubeFreeResidual

def subdivide (t : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0, lo, hi => decide (hi≤lo+1)
  | k+1, lo, hi =>
    if hi≤lo+1 then true else
    let mid := (lo+hi)/2
    if mid^3=t then rejects 114 mid else
    if mid^3<t then subdivide t k mid hi else subdivide t k lo mid

private theorem subdivide_sound {t z : ℤ} (fuel : ℕ) (lo hi : ℤ)
    (hlo : lo^3<t) (hhi : t<hi^3) (hz : z^3=t)
    (ok : subdivide t fuel lo hi=true) : rejects 114 z=true := by
  have ll : lo<z := (Odd.pow_lt_pow (show Odd 3 by decide)).mp (hz ▸ hlo)
  have rr : z<hi := (Odd.pow_lt_pow (show Odd 3 by decide)).mp (hz ▸ hhi)
  induction fuel generalizing lo hi with
  | zero => simp only [subdivide,decide_eq_true_eq] at ok; omega
  | succ k ih =>
    simp only [subdivide,if_neg (show ¬hi≤lo+1 by omega)] at ok
    split at ok
    · rename_i exact
      have eqn : (lo+hi)/2=z := (Odd.pow_injective (show Odd 3 by decide)) (exact.trans hz.symm)
      simpa [eqn] using ok
    split at ok
    · rename_i less
      exact ih _ _ less hhi ok ((Odd.pow_lt_pow (show Odd 3 by decide)).mp (hz ▸ less)) rr
    · have greater : t<((lo+hi)/2)^3 := by omega
      exact ih _ _ hlo greater ok ll ((Odd.pow_lt_pow (show Odd 3 by decide)).mp (hz ▸ greater))

def small (m u : ℤ) :=
  let t := 114-m*u^3
  decide ((-4096:ℤ)^3<t ∧ t<(4096:ℤ)^3) && subdivide t 13 (-4096) 4096

def low (m : ℤ) := (List.range 457).all fun i => small m ((i:ℤ)-228)

private theorem reject_sound {z : ℤ} (h : rejects 114 z=true) :
    ∀ x y : ℤ, x^3+y^3+z^3≠114 :=
  excludes_list (L:=[z]) (by simpa using h) (by simp)

private theorem low_sound {m u z : ℤ} (eqn : z^3+m*u^3=114) (hu : |u|≤228)
    (ok : low m=true) : ∀ x y : ℤ, x^3+y^3+z^3≠114 := by
  let i := (u+228).toNat
  have H := abs_le.mp hu
  have hi : (i:ℤ)=u+228 := Int.toNat_of_nonneg (by omega)
  have hr := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
  have hr' : small m u=true := by simpa [hi] using hr
  unfold small at hr'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hr'
  exact reject_sound (subdivide_sound 13 _ _ hr'.1.1 hr'.1.2 (by linear_combination eqn) hr'.2)

def endpoints (previous current : Point) : List ℕ → List Point
  | [] => []
  | h::rest =>
    let next := (previous.1+(h:ℤ)*current.1, previous.2+(h:ℤ)*current.2)
    next::endpoints current next rest

structure Row where
  m : ℕ
  floor : ℕ
  terms : List ℕ
deriving Repr

def valid (limit : ℤ) (r : Row) :=
  let first : Point := (r.floor,1)
  decide (0<r.m) && (decide (r.floor^3=r.m) ||
    (low r.m && check (r.m:ℤ) limit first (endpoints (1,0) first r.terms)))

private theorem not_two (x y : ℤ) : x^3+y^3≠114 := by
  have h := reject_sound (z:=0) (by decide +kernel) x y
  simpa using h

theorem row_sound (limit : ℤ) (r : Row) (ok : valid limit r=true)
    {z u : ℤ} (eqn : z^3+(r.m:ℤ)*u^3=114) (hlim : |u|≤limit) :
    ∀ x y : ℤ, x^3+y^3+z^3≠114 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ok
  obtain ⟨hm,cube|⟨lower,upper⟩⟩ := ok
  · have poweq : (r.floor:ℤ)^3=r.m := by exact_mod_cast cube
    exact False.elim (not_two z ((r.floor:ℤ)*u) (by rw [mul_pow,poweq]; exact eqn))
  by_cases su : |u|≤228
  · exact low_sound eqn su lower
  have hu : 229≤|u| := by omega
  have hm' : (1:ℤ)≤r.m := by exact_mod_cast hm
  have yes {v w : ℤ} (hv : 229≤w) (hw : w≤limit) (h : |v^3-(r.m:ℤ)*w^3|=114) : False :=
    no_large_solution hm' hv hw (r.floor,1) _ (by change (1:ℤ)≤w; omega) upper h
  rcases le_or_gt 0 u with hp|hp
  · rw [abs_of_nonneg hp] at hu hlim
    exact False.elim (yes (v:=-z) hu hlim (by rw [show (-z)^3-(r.m:ℤ)*u^3= -114 by linear_combination -eqn]; decide))
  · rw [abs_of_neg hp] at hu hlim
    exact False.elim (yes (v:=z) hu hlim (by rw [show z^3-(r.m:ℤ)*(-u)^3=114 by linear_combination eqn]; decide))

end ThreeCubesResearch.ResidualWindow

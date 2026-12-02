import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The rational-root step of the degree-five certificate. The separate
computer-algebra check verifies that this exact eliminant is an ideal
combination of the five coefficient equations. -/

namespace ThreeCubesResearch.QuinticEliminant

def coefficients : List ℤ := [
  31490253410802958862365261990336102528198486094770847971540992,
  -5659233251857265755147292453650469604183818839422202055491584,
  493912641169250502885842567746965607192188538945133497810944,
  -29556815740445071218337802364588584956220945788072271806464,
  1313306421400816081412877573700860710798891696844680724480,
  -51533345983315779619648152644152278758562837018936606720,
  2237532397969749621500411630326547978001779512829804544,
  -97300317824071340699296165238173279733626490195017728,
  3517726456272965345711748031781868301752265240215552,
  -82919747111829882385531230087372901738966532751360,
  603590846348868210388116568475419350253267058688,
  30567593276159714603008626401025519168427917312,
  -1361928733060071025449414364138629961560883200,
  26102735504981239582551556319626659738157056,
  -215311440654737359584410096366729406971904,
  724087408357427576349216893292016828416,
  -293088623327901620721250394764048128,
  101851834097030019709716867820032,
  210406783068130832318345472,
  -13776119035120152180576,
  -45596167046395344,
  -5831793440,
  25]

private def homogeneous {R : Type*} [CommRing R] (s : List ℤ) (x y : R) : R :=
  match s with
  | [] => 0
  | a::t => (a:R)*x^t.length+y*homogeneous t x y

private theorem map_homogeneous {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : List ℤ) (x y : R) : f (homogeneous s x y) = homogeneous s (f x) (f y) := by
  induction s with
  | nil => simp [homogeneous]
  | cons a t ih => simp [homogeneous,ih]

private theorem homogeneous_scale {R : Type*} [CommRing R] (a : ℤ) (t : List ℤ) (u v k : R) :
    homogeneous (a::t) (k*u) (k*v)=k^t.length*homogeneous (a::t) u v := by
  induction t generalizing a with
  | nil => simp [homogeneous]
  | cons b t ih =>
    simp only [homogeneous,List.length_cons,mul_pow,pow_succ]
    have e := ih b
    simp only [homogeneous,mul_pow] at e
    linear_combination k*v*e

def value {R : Type*} [CommRing R] (x : R) := homogeneous coefficients (x^3) 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem mod_17 (x : ZMod 17) : value x ≠ 0 := by fin_cases x <;> decide

private theorem projective {x y : ZMod 17} (hc : x ≠ 0 ∨ y ≠ 0) :
    homogeneous coefficients (x^3) (y^3) ≠ 0 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  by_cases hy : y=0
  · have hx := hc.resolve_right (not_not_intro hy)
    rw [hy]
    change ((31490253410802958862365261990336102528198486094770847971540992:ℤ):ZMod 17)*(x^3)^22+
      (0:ZMod 17)^3*_ ≠ 0
    simp only [zero_pow (by decide : 3≠0),zero_mul,add_zero]
    exact mul_ne_zero (by decide) (pow_ne_zero _ (pow_ne_zero _ hx))
  · have es := homogeneous_scale coefficients.head! coefficients.tail ((x/y)^3) 1 (y^3)
    change homogeneous coefficients (y^3*(x/y)^3) (y^3*1)=
      (y^3)^22*value (x/y) at es
    have he : y^3*(x/y)^3=x^3 := by field_simp
    rw [he,mul_one] at es
    rw [es]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hy)) (mod_17 _)

/-- The degree-66 eliminant in the normalized quadratic's constant
coefficient has no rational root. -/
theorem no_rational_root (h : ℚ) : value h ≠ 0 := by
  intro hz
  have he := homogeneous_scale coefficients.head! coefficients.tail (h^3) 1 ((h.den:ℚ)^3)
  change homogeneous coefficients ((h.den:ℚ)^3*h^3) ((h.den:ℚ)^3*1) =
    ((h.den:ℚ)^3)^22*value h at he
  have hn : (h.den:ℚ)*h=h.num := by
    have hh := h.num_div_den
    have hd : (h.den:ℚ)≠0 := by exact_mod_cast h.den_ne_zero
    field_simp at hh
    linear_combination -hh
  rw [← mul_pow,hn,mul_one,hz,mul_zero] at he
  have hi : homogeneous coefficients (h.num^3) ((h.den:ℤ)^3) = 0 := by
    apply Int.cast_injective (α:=ℚ)
    change (Int.castRingHom ℚ) _=(Int.castRingHom ℚ) (0:ℤ)
    rw [map_homogeneous,map_zero]
    simpa only [map_pow,Int.coe_castRingHom,Int.cast_natCast] using he
  have hm := congrArg (Int.castRingHom (ZMod 17)) hi
  rw [map_homogeneous] at hm
  simp only [map_pow,Int.coe_castRingHom,Int.cast_natCast,map_zero] at hm
  apply projective (x:=(h.num:ZMod 17)) (y:=(h.den:ZMod 17)) _ hm
  by_contra! bad
  have hn17 := (ZMod.intCast_zmod_eq_zero_iff_dvd h.num 17).mp bad.1
  have hd17 := (ZMod.natCast_eq_zero_iff h.den 17).mp bad.2
  have ndiv : 17 ∣ h.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hn17
  exact (by decide : ¬ (17:ℕ) ∣ 1) (h.reduced ▸ Nat.dvd_gcd ndiv hd17)

end ThreeCubesResearch.QuinticEliminant

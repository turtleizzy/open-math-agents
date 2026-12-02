import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Discriminant obstructions to splitting chords along a specific
cuspidal direction family on the surface of nine. -/
namespace ThreeCubesResearch.CuspSplitDirections

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def rad {R : Type*} [CommRing R] (a b c x y z e : R) : R :=
  (a*x^2+b*y^2+c*z^2)^2-12*e^3*(a^2*x+b^2*y+c^2*z)

def cusp {R : Type*} [CommRing R] (a b c u v : R) : R :=
  rad a b c (-54*u*v^2) (u^3+153*v^3) (2*u^3-180*v^3) (u^3-63*v^3)

def reduced {R : Type*} [CommRing R] (a b c u v : R) : R :=
  rad a b c (-18*u*v^2) (3*u^3+17*v^3) (6*u^3-20*v^3) (3*u^3-7*v^3)

theorem rescale (a b c u v : ℤ) :
    cusp a b c (3*u) v = 81^2 * reduced a b c u v := by
  dsimp [cusp, reduced, rad]; ring

theorem cusp_three (a b d u v : ℤ) :
    ∃ k : ℤ, cusp (3*a) b (-b+9*d) u v = 27 * (3*k - b*(b+d)*u^12) := by
  refine ⟨72*a^2*u^10*v^2 - 13608*a^2*u^7*v^5 + 1802088*a^2*u^4*v^8 - 18003384*a^2*u*v^11 - 648*a*b*u^8*v^4 + 221616*a*b*u^5*v^7 - 1942056*a*b*u^2*v^10 + 7776*a*d*u^8*v^4 - 1399680*a*d*u^5*v^7 + 62985600*a*d*u^2*v^10 + 12*b^2*u^9*v^3 + 7614*b^2*u^6*v^6 - 69012*b^2*u^3*v^9 - 2187*b^2*v^12 + 3*b*d*u^12 - 96*b*d*u^9*v^3 - 39528*b*d*u^6*v^6 + 1776816*b*d*u^3*v^9 + 55287360*b*d*v^12 - 8*d^2*u^12 + 936*d^2*u^9*v^3 + 83592*d^2*u^6*v^6 - 14935752*d^2*u^3*v^9 + 509658480*d^2*v^12, ?_⟩
  dsimp [cusp, rad]; ring

theorem reduced_three (a b d u v : ℤ) :
    ∃ k : ℤ, reduced (3*a) b (-b+9*d) u v = 27 * (3*k - b*(b+d)*v^12) := by
  refine ⟨648*a^2*u^10*v^2 - 4536*a^2*u^7*v^5 + 22248*a^2*u^4*v^8 - 8232*a^2*u*v^11 - 648*a*b*u^8*v^4 + 8208*a*b*u^5*v^7 - 2664*a*b*u^2*v^10 + 7776*a*d*u^8*v^4 - 51840*a*d*u^5*v^7 + 86400*a*d*u^2*v^10 - 27*b^2*u^12 + 36*b^2*u^9*v^3 + 846*b^2*u^6*v^6 - 284*b^2*u^3*v^9 + 216*b*d*u^12 - 288*b*d*u^9*v^3 - 4392*b*d*u^6*v^6 + 7312*b*d*u^3*v^9 + 8427*b*d*v^12 - 648*d^2*u^12 + 2808*d^2*u^9*v^3 + 9288*d^2*u^6*v^6 - 61464*d^2*u^3*v^9 + 77680*d^2*v^12, ?_⟩
  dsimp [reduced, rad]; ring


private theorem not_square27 (h g : ℤ) (h₃ : ¬(3:ℤ) ∣ g) :
    ¬ IsSquare (27*(3*h-g)) := by
  rintro ⟨w, hw⟩
  have pr : Prime (3:ℤ) := by norm_num
  have ha : (3:ℤ) ∣ w*w := ⟨9*(3*h-g), by linear_combination -hw⟩
  obtain ⟨b, rfl⟩ := (pr.dvd_mul.mp ha).elim id id
  have hb : b*b = 3*(3*h-g) := by linarith [hw]
  have hc : (3:ℤ) ∣ b*b := ⟨3*h-g,hb⟩
  obtain ⟨c, rfl⟩ := (pr.dvd_mul.mp hc).elim id id
  exact h₃ ⟨h-c^2, by nlinarith [hb]⟩

private theorem good_h {b d x : ℤ} (hb : ¬(3:ℤ) ∣ b) (hd : ¬(3:ℤ) ∣ b+d)
    (hx : ¬(3:ℤ) ∣ x) : ¬(3:ℤ) ∣ b*(b+d)*x^12 := by
  have pr : Prime (3:ℤ) := by norm_num
  intro hh
  rcases pr.dvd_mul.mp hh with h|h
  · exact (pr.dvd_mul.mp h).elim hb hd
  · exact hx (pr.dvd_of_dvd_pow h)

private theorem remove81 {z : ℤ} (h : IsSquare (81^2*z)) : IsSquare z := by
  obtain ⟨y, hy⟩ := h
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(y:ℚ)/81, ?_⟩
  have hh := congrArg (Int.castRingHom ℚ) hy
  push_cast at hh
  norm_num at hh
  linear_combination (1/6561 : ℚ)*hh

theorem obstruction_three {a b d u v : ℤ} (hb : ¬(3:ℤ) ∣ b)
    (hd : ¬(3:ℤ) ∣ b+d) (hprim : ¬(3:ℤ) ∣ u ∨ ¬(3:ℤ) ∣ v) :
    ¬ IsSquare (cusp (3*a) b (-b+9*d) u v) := by
  by_cases hu : (3:ℤ) ∣ u
  · obtain ⟨s, rfl⟩ := hu
    have hv := hprim.resolve_left (not_not_intro (dvd_mul_right _ s))
    obtain ⟨k, hk⟩ := reduced_three a b d s v
    intro hh
    rw [rescale] at hh
    have hh' := remove81 hh
    rw [hk] at hh'
    exact not_square27 k _ (good_h hb hd hv) hh'
  · obtain ⟨k, hk⟩ := cusp_three a b d u v
    rw [hk]
    exact not_square27 k _ (good_h hb hd hu)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem thirteen : ∀ u v y : ZMod 13,
    (u ≠ 0 ∨ v ≠ 0) → cusp 0 6 1 u v ≠ y*y := by decide

theorem obstruction_thirteen {a b c u v : ℤ}
    (ha : (a:ZMod 13) = 0) (hb : (b:ZMod 13) = 6 * (c:ZMod 13))
    (hc : (c:ZMod 13) ≠ 0) (hprim : ¬(13:ℤ) ∣ u ∨ ¬(13:ℤ) ∣ v) :
    ¬ IsSquare (cusp a b c u v) := by
  rintro ⟨y, hy⟩
  have hh : cusp (a:ZMod 13) b c u v = (y:ZMod 13)*y := by
    have h := congrArg (Int.castRingHom (ZMod 13)) hy
    unfold cusp rad at *
    simpa using h
  have hn : ((u:ZMod 13) ≠ 0 ∨ (v:ZMod 13) ≠ 0) := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hprim
  apply thirteen (u:ZMod 13) (v:ZMod 13) ((y:ZMod 13)/(c:ZMod 13)) hn
  rw [ha, hb] at hh
  have scaled : cusp 0 (6*(c:ZMod 13)) c u v =
      (c:ZMod 13)^2*cusp 0 6 1 (u:ZMod 13) (v:ZMod 13) := by dsimp [cusp,rad]; ring
  rw [scaled] at hh
  field_simp
  linear_combination hh

theorem both_orders (k u v : ℤ)
    (h₁₃ : ¬(13:ℤ) ∣ u ∨ ¬(13:ℤ) ∣ v)
    (h₃ : ¬(3:ℤ) ∣ u ∨ ¬(3:ℤ) ∣ v) :
    ¬ IsSquare (cusp (39*k) (-46) 1 u v) ∧
    ¬ IsSquare (cusp (39*k) 1 (-46) u v) := by
  constructor
  · apply obstruction_thirteen (a:=39*k) (b:=-46) (c:=1) _ _ _ h₁₃
    · push_cast
      have : (39 : ZMod 13) = 0 := by decide
      rw [this, zero_mul]
    · decide
    · decide
  · have hh := obstruction_three (a:=13*k) (b:=1) (d:=-5) (u:=u) (v:=v)
      (by decide) (by decide) h₃
    convert hh using 2
    ring

#print axioms both_orders
end ThreeCubesResearch.CuspSplitDirections

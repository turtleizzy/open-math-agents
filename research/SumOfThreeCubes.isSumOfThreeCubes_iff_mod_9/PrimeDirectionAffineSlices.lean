import RamifiedPrimeDirectionSquare

/-! Affine directions with fixed sum of two coordinates. The square-gap bound
holds for an arbitrary leading coefficient, including composite values. -/
namespace ThreeCubesResearch.PrimeDirectionAffineSlices
open RamifiedPrimeDirectionSquare

def defect {R : Type*} [CommRing R] (a b c h : R) : R :=
  (3+3*h^3)*(3*b)^2 - (3*b)*(-3*a+27*b+9*c*h^2) + (-a+9*b)^2+9*c^2*h

theorem evaluate (a b c u h : ℤ) :
    leading u 1 h * (3*b)^2 - (3*b)*middle a b c u 1 h + constant a b c u 1 h =
      defect a b c h ∧
    27*b*defect a b c h =
      a^3+(-a+9*b)^3+(3*c)^3-(3*c-9*b*h)^3 := by
  constructor <;> dsimp [leading, middle, constant, defect] <;> ring

theorem square_gap {l q m b s : ℤ} (square : s^2=m^2-4*q*b)
    (nonzero : 4*b*(q*l^2-m*l+b) ≠ 0) :
    |l*m-2*b| ≤ |4*b*(q*l^2-m*l+b)| := by
  let x := l*m-2*b
  let y := l*s
  have eq : (x-y)*(x+y)=4*b*(q*l^2-m*l+b) := by
    dsimp [x,y]
    linear_combination -(l^2)*square
  have nz : (x-y)*(x+y)≠0 := eq ▸ nonzero
  have dvdabs {z w : ℤ} (h : z∣w) (hn : w≠0) : |z|≤|w| := by
    simpa only [Int.natCast_natAbs] using
      Int.ofNat_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr h))
  have hm := dvdabs (dvd_mul_right (x-y) (x+y)) nz
  have hp := dvdabs (dvd_mul_left (x+y) (x-y)) nz
  rw [eq] at hm hp
  have hsum := abs_add_le (x-y) (x+y)
  rw [show x-y+(x+y)=2*x by ring, abs_mul, abs_of_nonneg (by decide : (0:ℤ)≤2)] at hsum
  change |x| ≤ _
  linarith

theorem affine_gap {a b c u h s n : ℤ}
    (src : a^3+(-a+9*b)^3+(3*c)^3=27*n) (nc : ∀ v : ℤ, n≠v^3)
    (au : ¬(3:ℤ)∣a)
    (sq : s^2=(middle a b c u 1 h)^2-4*(leading u 1 h)*(constant a b c u 1 h)) :
    |(3*b)*middle a b c u 1 h - 2*constant a b c u 1 h| ≤
      |4*(constant a b c u 1 h)*defect a b c h| := by
  obtain ⟨ev,rel⟩ := evaluate a b c u h
  have bz : constant a b c u 1 h ≠ 0 := by
    intro hz
    have ht := congrArg (fun x : ℤ => (x : ZMod 3)) hz
    dsimp [constant] at ht
    push_cast at ht
    have hc : (3 : ZMod 3) = 0 := by decide
    have ded : (a : ZMod 3)^2=0 := by
      linear_combination ht + (6*(a:ZMod 3)*b-2*a*b*u-27*b^2+9*b^2*u-3*c^2*h)*hc
    have az : (a : ZMod 3)=0 := (pow_eq_zero_iff (by decide)).mp ded
    exact au ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp az)
  have dz : defect a b c h ≠ 0 := by
    intro dz
    rw [dz, mul_zero, src] at rel
    apply nc (c-3*b*h)
    linarith only [show 27*n-27*(c-3*b*h)^3=0 by linear_combination -rel]
  have nz := mul_ne_zero (mul_ne_zero (by decide : (4:ℤ)≠0) bz) dz
  rw [mul_comm (3*b) (middle a b c u 1 h)] at ev
  rw [←ev] at nz ⊢
  exact square_gap sq nz

def hallU {R : Type*} [CommRing R] (w d t : R) : R := 72*t^3-9*w*t+d
def hallH {R : Type*} [CommRing R] (w t : R) : R := w-12*t^2
def hallQ {R : Type*} [CommRing R] (w d t : R) : R :=
  72*(2*d-3)*t^3-27*w^2*t^2-9*(2*d-3)*w*t+d^2-3*d+3+3*w^3

theorem hall_form {R : Type*} [CommRing R] (w d t : R) :
    leading (hallU w d t) 1 (hallH w t)=hallQ w d t := by
  dsimp [leading,hallU,hallH,hallQ]; ring

theorem hall_mod_seven (w d t : ZMod 7) (hw : w=0) (hd : d=2) :
    hallQ w d t ≠ 0 := by
  subst w; subst d
  exact (show ∀ t : ZMod 7, hallQ 0 2 t≠0 by decide) t

theorem near_squares (u h : ℤ) (lo : u>3*h^3+2) (h0 : h≥0) :
    (u-2)^2 < leading u 1 h ∧ leading u 1 h < (u-1)^2 := by
  dsimp [leading]
  have hpos : 0≤h^3 := by positivity
  constructor <;> nlinarith

theorem fixed_sum_mordell {f s x z : ℤ}
    (src : x^3+(s-x)^3+z^3=f) :
    ((6*s)^2*(2*x-s))^2 = (-12*s*z)^3 + 432*s^3*(4*f-s^3) := by
  linear_combination 1728*s^3*src

theorem square_completion {R : Type*} [CommRing R] (u s h : R) :
    4*leading u (s^2) h=(s*(2*u-3*s^2))^2+3*s^6+12*h^3 := by
  dsimp [leading]; ring

theorem gaussian_obstruction (s h y : ZMod 27) (hs : s.val%3≠0) :
    y^2≠3*s^6+12*h^3 := by
  have hs' := (show ∀ s : ZMod 27, s.val%3≠0 → 3*s^6=3 by decide) s hs
  have hh := (show ∀ h : ZMod 27, 12*h^3=0 ∨ 12*h^3=12 ∨ 12*h^3=15 by decide) h
  have hy := (show ∀ y : ZMod 27, y^2≠3+0 ∧ y^2≠3+12 ∧ y^2≠3+15 by decide) y
  rw [hs']
  rcases hh with h0|h1|h2
  · rw [h0]; exact hy.1
  · rw [h1]; exact hy.2.1
  · rw [h2]; exact hy.2.2

#print axioms square_completion
#print axioms gaussian_obstruction
#print axioms evaluate
#print axioms square_gap
#print axioms affine_gap
#print axioms hall_form
#print axioms hall_mod_seven
#print axioms near_squares
#print axioms fixed_sum_mordell
end ThreeCubesResearch.PrimeDirectionAffineSlices

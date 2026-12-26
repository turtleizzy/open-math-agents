import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact target transfer on the diagonal genus-one cover of class seven. -/
namespace ThreeCubesResearch.Dec26DescentSevenTorsor

theorem endpoints {u v w n : ℤ} (level : u^3+7*v^3=n*w^3) :
    u^3+(-v)^3+(2*v)^3=n*w^3 ∧
    (3*u)^3+(4*v)^3+(5*v)^3=n*(3*w)^3 := by
  constructor
  · linear_combination level
  · linear_combination 27*level

/-- The Kummer-image map on the affine cover, with denominator one in the formula. -/
theorem kummer_image {K : Type*} [CommRing K] (u v n : K)
    (level : u^3+7*v^3=n) :
    (-7*u^3)*(-7*u^3+7*n)=(-7*u*v)^3 := by
  rw [←level]
  ring

theorem primitive_at_three :
    ∀ u v w : ZMod 9,
    (u^3+7*v^3=3*w^3 ∨ u^3+7*v^3=6*w^3) →
    ¬ (u^3=0 ∧ v^3=0 ∧ w^3=0) →
      u^3≠0 ∧ v^3≠0 ∧ w^3≠0 := by decide +kernel

theorem exclude_class_three_at_seven :
    ∀ a b : ZMod 7, a^3=9*b^3 → a=0 ∧ b=0 := by decide +kernel

theorem local_three_seeds :
    ∀ m : ZMod 9, m^3≠0 →
      3*m-7=1 ∨ 3*m-7=(-1) ∨ 3*m+7=1 ∨ 3*m+7=(-1) := by
  decide +kernel

/-- A nonzero residue in an unramified Kummer class must be a cube whenever
the two nonzero cubic terms cancel at the ramified prime. -/
theorem unit_cube_filter {K : Type*} [Field K] (a b s : K) (hb : b≠0)
    (hs : s≠0) (rel : a^3=s^2*b^3) : ∃ x : K, x^3=s := by
  refine ⟨(a/b)^2/s,?_⟩
  field_simp
  linear_combination (a^3+s^2*b^3)*rel

/-- Projective primitivity is supplied as a Bezout identity. -/
theorem exact_denominators {u v w a b c : ℤ} (hw : w≠0)
    (prim : a*u+b*v+c*w=1) (hv : ¬ 3 ∣ v) (e : ℤ) :
    (w ∣ e*u ∧ w ∣ e*(-v) ∧ w ∣ e*(2*v) ↔ w ∣ e) ∧
    (3*w ∣ e*(3*u) ∧ 3*w ∣ e*(4*v) ∧ 3*w ∣ e*(5*v) ↔ 3*w ∣ e) := by
  have basic : ∀ t : ℤ, w ∣ t*u → w ∣ t*v → w ∣ t := by
    intro t ⟨r,hr⟩ ⟨s,hs⟩
    refine ⟨a*r+b*s+c*t,?_⟩
    linear_combination a*hr+b*hs-t*prim
  constructor
  · constructor
    · rintro ⟨hu,⟨r,hr⟩,_⟩
      exact basic _ hu ⟨-r,by linear_combination -hr⟩
    · rintro ⟨r,rfl⟩
      exact ⟨⟨r*u,by ring⟩,⟨r*(-v),by ring⟩,⟨r*(2*v),by ring⟩⟩
  · constructor
    · rintro ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩
      obtain ⟨j,hj⟩ := basic e ⟨r,by linarith only [show 3*(e*u-w*r)=0 by linear_combination hr]⟩
        ⟨3*(t-s),by linear_combination ht-hs⟩
      have eq : w*(j*v)=w*(3*(t-s)) := by
        rw [hj] at ht hs
        linear_combination ht-hs
      have hdiv : 3 ∣ j*v := ⟨t-s,mul_left_cancel₀ hw eq⟩
      have hprime : Prime (3:ℤ) := Int.prime_three
      obtain ⟨k,hk⟩ := (hprime.dvd_mul.mp hdiv).resolve_right hv
      exact ⟨k,by rw [hj,hk]; ring⟩
    · rintro ⟨r,rfl⟩
      exact ⟨⟨r*(3*u),by ring⟩,⟨r*(4*v),by ring⟩,⟨r*(5*v),by ring⟩⟩


theorem level267 :
    (31:ℤ)^3+7*8^3=267*5^3 ∧
    (-10:ℤ)^3+1267=267 ∧
    (40:ℤ)^3+(-31)^3=27*1267 ∧ (11:ℤ)^3+(-4)^3=1267 := by decide

/-- In characteristic 11 the duplication formula precludes a half of either
point with abscissa eight on the integral image curve. -/
theorem level267_no_half :
    ∀ x y : ZMod 11, y*(y+1869)=x^3 →
      (8+2*x)*(2*y+1869)^2≠9*x^4 := by decide +kernel

theorem level267_residues :
    (-7*31*8 : ZMod 11)=8*5^2 ∧ (-7*31^3 : ZMod 11)=3*5^3 := by decide

end ThreeCubesResearch.Dec26DescentSevenTorsor

#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.endpoints
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.kummer_image
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.primitive_at_three
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.exclude_class_three_at_seven
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.local_three_seeds
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.unit_cube_filter
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.exact_denominators

#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.level267
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.level267_no_half
#print axioms ThreeCubesResearch.Dec26DescentSevenTorsor.level267_residues

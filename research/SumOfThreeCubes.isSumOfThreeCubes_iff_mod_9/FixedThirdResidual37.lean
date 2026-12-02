import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The last local check in the integral cubic-field descent on
z³ + 1765570021 k³ = 114. The class enumeration takes place in PARI. -/

namespace ThreeCubesResearch.FixedThirdResidual37

abbrev Coordinates (R : Type*) := R × R × R

def times {R : Type*} [CommRing R] (x y : Coordinates R) : Coordinates R :=
  let (a,b,c) := x
  let (d,e,f) := y
  (a*d+114*(b*f+c*e), a*e+b*d+114*c*f, a*f+b*e+c*d)

def evaluate {R : Type*} [CommRing R] (t : R) (x : Coordinates R) : R :=
  x.1+x.2.1*t+x.2.2*t^2

theorem represents {R : Type*} [CommRing R] (t : R) (ht : t^3=114)
    (x y : Coordinates R) :
    evaluate t (times x y)=evaluate t x * evaluate t y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := y
  unfold evaluate times
  dsimp only
  linear_combination -(b*f+c*e+c*f*t)*ht

def beta {R : Type*} [CommRing R] : Coordinates R :=
  (854131525, -561108386, 79391784)

theorem empty_at_nine (u : Coordinates (ZMod 9)) (z : ZMod 9) :
    times beta (times (times u u) u) ≠ (z,-1,0) := by
  have table : ∀ u : Coordinates (ZMod 9),
      (times beta (times (times u u) u)).2 ≠ (-1,0) := by decide +kernel
  exact fun h => table u (congrArg Prod.snd h)

theorem no_integer_cover {z k : ℤ}
    (cover : z^3+1765570021*k^3=114 →
      ∃ u : Coordinates (ZMod 9), times beta (times (times u u) u)=((z : ZMod 9),-1,0)) :
    z^3+1765570021*k^3≠114 := by
  intro rep
  obtain ⟨u,E⟩ := cover rep
  exact empty_at_nine u z E

end ThreeCubesResearch.FixedThirdResidual37

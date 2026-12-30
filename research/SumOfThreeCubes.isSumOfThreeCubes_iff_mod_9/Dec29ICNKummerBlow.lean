import TangentPencil

/-! The secant involution and its normalized value near its center. -/

namespace ThreeCubesResearch.ICN.Kummer
open CubicPath TangentPencil
variable {R : Type*} [CommRing R]

def shifted (P V : Point R) (h : R) : Point R := fun i => P i + h*V i

def lifted (n : R) (P V : Point R) (h : R) : Point R :=
  fun i => third n P V i - h*surface n V * V i

theorem return_scale {n : R} {P Q : Point R} (hp : On n P) :
    chord n P (chord n P Q) = scale (-(mix n P Q)^3) Q := by
  let a := mix n P Q
  let b := mix n Q P
  have h₁ : mix n P (chord n P Q) = -a^2 := by
    change mix n P (fun i => b*P i-a*Q i) = -a^2
    have ha : mix n P Q = a := rfl
    unfold mix at ha ⊢
    unfold On at hp
    linear_combination b*hp - a*ha
  have h₂ : mix n (chord n P Q) P = -(a^2)*b := by
    have ha : mix n P Q = a := rfl
    have hb : mix n Q P = b := rfl
    change mix n (fun i => b*P i-a*Q i) P = -(a^2)*b
    unfold mix at ha hb ⊢
    unfold On at hp
    linear_combination b^2*hp - 2*a*b*ha + a^2*hb
  funext i
  change mix n (chord n P Q) P * P i - mix n P (chord n P Q) * (b * P i - a * Q i) =
    -a^3 * Q i
  rw [h₁,h₂]
  ring

theorem tangent_step {n h : R} {P V : Point R}
    (hp : On n P) (hq : On n (shifted P V h)) :
    3*h*mix n P V + 3*h^2*mix n V P + h^3*surface n V = 0 := by
  unfold On at hp hq
  unfold shifted at hq
  unfold mix surface
  linear_combination hq - hp

theorem lifted_chord {n h : R} {P V : Point R}
    (hp : On n P) (hq : On n (shifted P V h)) :
    scale (-3) (chord n P (shifted P V h)) = scale (h^3) (lifted n P V h) := by
  have step := tangent_step hp hq
  have h₁ : mix n P (shifted P V h) = h*mix n P V := by
    unfold mix shifted
    unfold On at hp
    linear_combination hp
  have h₂ : mix n (shifted P V h) P = 2*h*mix n P V + h^2*mix n V P := by
    unfold mix shifted
    unfold On at hp
    linear_combination hp
  funext i
  unfold scale chord
  rw [h₁,h₂]
  unfold shifted lifted third
  linear_combination (h*V i-P i)*step

theorem lifted_axis {n h x : R} {P U : Point R}
    (hh : h = 0) (hu : U 3 = 0) :
    lifted n P (scale x U) h 3 = x^3 * (surface n U * P 3) := by
  subst h
  unfold lifted
  rw [third_scale]
  simp [scale,third,hu]

#print axioms return_scale
#print axioms tangent_step
#print axioms lifted_chord
#print axioms lifted_axis
end ThreeCubesResearch.ICN.Kummer

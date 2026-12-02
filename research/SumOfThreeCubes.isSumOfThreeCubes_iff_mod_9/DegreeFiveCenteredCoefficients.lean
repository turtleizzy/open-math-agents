import DegreeFiveCenteredEquations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ThreeCubesResearch.DegreeFiveCenteredCoefficients

open Polynomial ThreeCubesResearch.DegreeFiveCenteredEquations

set_option maxHeartbeats 7000000
set_option maxRecDepth 10000

def AffineIdentity (a u v w z e0 e1 e2 e3 e4 h : ℚ) : Prop :=
  ∃ m n : ℚ, ∀ t : ℚ,
    (t^4+u*t^3+v*t^2+w*t+z)^3 - (t^2+a)*(t^5+e4*t^4+e3*t^3+e2*t^2+e1*t+e0)^2 - h*(t^2+a)^3 = m*t+n

private theorem affine_coefficients (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 m n : ℚ)
    (he : ∀ t : ℚ, k0 * t^0 + k1 * t^1 + k2 * t^2 + k3 * t^3 + k4 * t^4 + k5 * t^5 + k6 * t^6 + k7 * t^7 + k8 * t^8 + k9 * t^9 + k10 * t^10 + k11 * t^11 = m*t+n) :
    k2 = 0 ∧ k3 = 0 ∧ k4 = 0 ∧ k5 = 0 ∧ k6 = 0 ∧ k7 = 0 ∧ k8 = 0 ∧ k9 = 0 ∧ k10 = 0 ∧ k11 = 0 := by
  let P : ℚ[X] := C k0 * X^0 + C k1 * X^1 + C k2 * X^2 + C k3 * X^3 + C k4 * X^4 + C k5 * X^5 + C k6 * X^6 + C k7 * X^7 + C k8 * X^8 + C k9 * X^9 + C k10 * X^10 + C k11 * X^11
  have hp : P = C m * X + C n := by
    apply Polynomial.funext
    intro t
    simpa only [P,eval_add,eval_mul,eval_C,eval_pow,eval_X] using he t
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 2) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 3) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 4) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 5) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 6) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 7) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 8) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 9) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 10) hp
  · simpa [P] using congrArg (fun p : ℚ[X] => p.coeff 11) hp

theorem zero_of_affine (a v w z e0 e1 e2 e3 e4 : ℚ)
    (he : AffineIdentity a 0 v w z e0 e1 e2 e3 e4 (1/108)) :
    ZeroChart a v w z := by
  obtain ⟨m,n,he⟩ := he
  obtain ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := affine_coefficients
    (-a ^ 3/108 - a * e0 ^ 2 + z ^ 3)
    (-2 * a * e0 * e1 + 3 * w * z ^ 2)
    (-a ^ 2/36 - 2 * a * e0 * e2 - a * e1 ^ 2 - e0 ^ 2 + 3 * v * z ^ 2 + 3 * w ^ 2 * z)
    (-2 * a * e0 * e3 - 2 * a * e1 * e2 - 2 * e0 * e1 + 6 * v * w * z + w ^ 3)
    (-2 * a * e0 * e4 - 2 * a * e1 * e3 - a * e2 ^ 2 - a/36 - 2 * e0 * e2 - e1 ^ 2 + 3 * v ^ 2 * z + 3 * v * w ^ 2 + 3 * z ^ 2)
    (-2 * a * e0 - 2 * a * e1 * e4 - 2 * a * e2 * e3 - 2 * e0 * e3 - 2 * e1 * e2 + 3 * v ^ 2 * w + 6 * w * z)
    (-2 * a * e1 - 2 * a * e2 * e4 - a * e3 ^ 2 - 2 * e0 * e4 - 2 * e1 * e3 - e2 ^ 2 + v ^ 3 + 6 * v * z + 3 * w ^ 2 - 1/108)
    (-2 * a * e2 - 2 * a * e3 * e4 - 2 * e0 - 2 * e1 * e4 - 2 * e2 * e3 + 6 * v * w)
    (-2 * a * e3 - a * e4 ^ 2 - 2 * e1 - 2 * e2 * e4 - e3 ^ 2 + 3 * v ^ 2 + 3 * z)
    (-2 * a * e4 - 2 * e2 - 2 * e3 * e4 + 3 * w)
    (-a - 2 * e3 - e4 ^ 2 + 3 * v)
    (-2 * e4)
    m n (fun t => by linear_combination he t)
  have d4 : e4 = 0 := by
    linear_combination -h11/2
  have d3 : e3 = -a/2 + 3 * v/2 := by
    simp only [d4] at h10
    linear_combination -h10/2
  have d2 : e2 = 3 * w/2 := by
    simp only [d4,d3] at h9
    linear_combination -h9/2
  have d1 : e1 = 3 * a ^ 2/8 - 3 * a * v/4 + 3 * v ^ 2/8 + 3 * z/2 := by
    simp only [d4,d3,d2] at h8
    linear_combination -h8/2
  have d0 : e0 = -3 * a * w/4 + 3 * v * w/4 := by
    simp only [d4,d3,d2,d1] at h7
    linear_combination -h7/2
  simp only [d4,d3,d2,d1,d0] at h2 h3 h4 h5 h6
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold zero1
    linear_combination (576)*h2
  · unfold zero2
    linear_combination (16)*h3
  · unfold zero3
    linear_combination (576)*h4
  · unfold zero4
    linear_combination (8/3)*h5
  · unfold zero5
    linear_combination (216)*h6

theorem nonzero_of_affine (a v w z e0 e1 e2 e3 e4 h : ℚ)
    (hn : h ≠ 0) (he : AffineIdentity a 1 v w z e0 e1 e2 e3 e4 h) :
    NonzeroChart a v w z := by
  obtain ⟨m,n,he⟩ := he
  obtain ⟨h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := affine_coefficients
    (-a ^ 3 * h - a * e0 ^ 2 + z ^ 3)
    (-2 * a * e0 * e1 + 3 * w * z ^ 2)
    (-3 * a ^ 2 * h - 2 * a * e0 * e2 - a * e1 ^ 2 - e0 ^ 2 + 3 * v * z ^ 2 + 3 * w ^ 2 * z)
    (-2 * a * e0 * e3 - 2 * a * e1 * e2 - 2 * e0 * e1 + 6 * v * w * z + w ^ 3 + 3 * z ^ 2)
    (-2 * a * e0 * e4 - 2 * a * e1 * e3 - a * e2 ^ 2 - 3 * a * h - 2 * e0 * e2 - e1 ^ 2 + 3 * v ^ 2 * z + 3 * v * w ^ 2 + 6 * w * z + 3 * z ^ 2)
    (-2 * a * e0 - 2 * a * e1 * e4 - 2 * a * e2 * e3 - 2 * e0 * e3 - 2 * e1 * e2 + 3 * v ^ 2 * w + 6 * v * z + 3 * w ^ 2 + 6 * w * z)
    (-2 * a * e1 - 2 * a * e2 * e4 - a * e3 ^ 2 - 2 * e0 * e4 - 2 * e1 * e3 - e2 ^ 2 - h + v ^ 3 + 6 * v * w + 6 * v * z + 3 * w ^ 2 + 3 * z)
    (-2 * a * e2 - 2 * a * e3 * e4 - 2 * e0 - 2 * e1 * e4 - 2 * e2 * e3 + 3 * v ^ 2 + 6 * v * w + 3 * w + 6 * z)
    (-2 * a * e3 - a * e4 ^ 2 - 2 * e1 - 2 * e2 * e4 - e3 ^ 2 + 3 * v ^ 2 + 3 * v + 6 * w + 3 * z)
    (-2 * a * e4 - 2 * e2 - 2 * e3 * e4 + 6 * v + 3 * w + 1)
    (-a - 2 * e3 - e4 ^ 2 + 3 * v + 3)
    (3 - 2 * e4)
    m n (fun t => by linear_combination he t)
  have d4 : e4 = 3/2 := by
    linear_combination -h11/2
  have d3 : e3 = -a/2 + 3 * v/2 + 3/8 := by
    simp only [d4] at h10
    linear_combination -h10/2
  have d2 : e2 = -3 * a/4 + 3 * v/4 + 3 * w/2 - 1/16 := by
    simp only [d4,d3] at h9
    linear_combination -h9/2
  have d1 : e1 = 3 * a ^ 2/8 - 3 * a * v/4 - 3 * a/16 + 3 * v ^ 2/8 - 3 * v/16 + 3 * w/4 + 3 * z/2 + 3/128 := by
    simp only [d4,d3,d2] at h8
    linear_combination -h8/2
  have d0 : e0 = 9 * a ^ 2/16 - 3 * a * v/8 - 3 * a * w/4 + a/32 - 3 * v ^ 2/16 + 3 * v * w/4 + 3 * v/32 - 3 * w/16 + 3 * z/4 - 3/256 := by
    simp only [d4,d3,d2,d1] at h7
    linear_combination -h7/2
  simp only [d4,d3,d2,d1,d0] at h2 h3 h4 h5 h6
  have hh : h = shape a v w z/512 := by
    unfold shape
    linear_combination -h6
  simp only [hh] at h2 h3 h4 h5
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro heq
    apply hn
    rw [hh,heq]
    norm_num
  · simp only [nonzero1,shape] at h2 ⊢
    linear_combination (65536/3)*h2
  · simp only [nonzero2] at h3 ⊢
    linear_combination (16384)*h3
  · simp only [nonzero3,shape] at h4 ⊢
    linear_combination (16384/3)*h4
  · simp only [nonzero4] at h5 ⊢
    linear_combination (256/3)*h5

end ThreeCubesResearch.DegreeFiveCenteredCoefficients

import Dec30HAProbeDiv
import Dec29SevenResonance

/-! Uniform size estimates for the affine and linear parts of the gradient pairing. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}

def Probe.width (Z : Probe n D A) := 1 + 3*sz Z.U + 3*sz Z.V + |Z.a| + |Z.b|

def Probe.cap (Z : Probe n D A) := (1+(-disc D))*Z.width^2

theorem Probe.width_pos (Z : Probe n D A) : 0 < Z.width := by
  have a := sz_nonneg Z.U
  have b := sz_nonneg Z.V
  unfold width
  positivity

theorem Probe.cap_pos (Z : Probe n D A) (h : Good n D A) : 0 < Z.cap := by
  have d := neg_pos.mpr (negative h.big)
  have a := Z.width_pos
  unfold cap
  positivity

theorem Probe.bound_general (Z : Probe n D A) (h : Good n D A) {w : ℤ × ℤ}
    (a : |w.1| ≤ Z.width*C) (b : |w.2| ≤ Z.width*C) :
    norm2 D w ≤ Z.cap*C^2 := by
  have d := neg_pos.mpr (negative h.big)
  have e {u : ℤ} (v : |u| ≤ Z.width*C) : u^2 ≤ (Z.width*C)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) v _
  unfold norm2 cap
  rw [mul_assoc,←mul_pow,add_mul,one_mul]
  exact add_le_add (e a) (mul_le_mul_of_nonneg_left (e b) d.le)

theorem Probe.upper (Z : Probe n D A) (h : Good n D A) (X : Vec) :
    norm2 D (Z.read X) ≤ Z.cap*(1+sz X)^2 := by
  have e (V : Vec) (t : ℤ) (r : 3*sz V ≤ Z.width) (u : |t| ≤ Z.width) :
      |dot X V-t| ≤ Z.width*(1+sz X) := by
    apply (abs_sub _ _).trans
    rw [mul_add,mul_one,add_comm Z.width]
    apply add_le_add _ u
    apply (Seven.dot_le _ _).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right r (sz_nonneg X)
  have a := sz_nonneg Z.U
  have b := sz_nonneg Z.V
  apply Z.bound_general h
  · exact e Z.U Z.a (by unfold width;linarith [abs_nonneg Z.a,abs_nonneg Z.b]) (by unfold width;linarith [abs_nonneg Z.a,abs_nonneg Z.b])
  exact e Z.V Z.b (by unfold width;linarith [abs_nonneg Z.a,abs_nonneg Z.b]) (by unfold width;linarith [abs_nonneg Z.a,abs_nonneg Z.b])

theorem Probe.diff_upper (Z : Probe n D A) (h : Good n D A) (X : Vec) :
    norm2 D (dot X Z.U,dot X Z.V) ≤ Z.cap*sz X^2 := by
  have e (V : Vec) (r : 3*sz V ≤ Z.width) : |dot X V| ≤ Z.width*sz X := by
    apply (Seven.dot_le _ _).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right r (sz_nonneg X)
  have a := sz_nonneg Z.U
  have b := sz_nonneg Z.V
  exact Z.bound_general h (e Z.U (by unfold width;linarith [abs_nonneg Z.a,abs_nonneg Z.b])) (e Z.V (by unfold width;linarith [abs_nonneg Z.a,abs_nonneg Z.b]))

#print axioms Probe.cap_pos
#print axioms Probe.upper
#print axioms Probe.diff_upper

end
end ThreeCubesResearch.HA

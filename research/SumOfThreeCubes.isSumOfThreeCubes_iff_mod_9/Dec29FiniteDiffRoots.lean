import Dec29FiniteDiffSmooth
import Mathlib.Tactic.Choose

/-! Square roots along an arithmetic progression chosen on a single branch. -/
namespace ThreeCubesResearch.FiniteDiff

variable {R : Type} [CommRing R]
variable {f g : ℕ → R} {A B C s : R}

theorem Smooth.inv {n : ℕ} (h : Smooth s n 0 f) (e : ∀ i, f i*g i = 1) :
    Smooth s n 0 g := by
  induction n with
  | zero => exact Smooth.start _ _
  | succ n ih =>
    have p := ih h.lower
    have he : inc g = (fun i => (-1 : R)*(g i*g (i+1) * inc f i)) := by
      funext i
      unfold inc
      linear_combination g i * e (i+1) - g (i+1) * e i
    apply Smooth.extend
    · rw [he]
      exact ((p.mul p.shift).mul h.step).scale _
    intro i
    simp

theorem smooth_root (e : ∀ i : ℕ, A*(f i)^2 = B + s*C*i)
    (h : ∀ i, IsUnit (A*(f (i+1)+f i))) (n : ℕ) : Smooth s n 0 f := by
  choose g hg using fun i => (h i).exists_right_inv
  have he : inc f = fun i => s*(C*g i) := by
    funext i
    apply (h i).mul_left_cancel
    unfold inc
    have hi := e (i+1)
    push_cast at hi
    linear_combination hi - e i - s*C*hg i
  induction n with
  | zero => exact Smooth.start _ _
  | succ n ih =>
    have inv := ((ih.shift.add ih).scale A).inv hg
    apply Smooth.extend
    · rw [he]
      intro k hk i
      rw [diff_mul,pow_succ']
      exact mul_dvd_mul_left s ((inv.scale C) k hk i)
    intro i
    simp

theorem smooth_error (e : ∀ i : ℕ, A*(f i)^2 = B + s*C*i)
    (h : ∀ i, IsUnit (A*(f (i+1)+f i))) (k i : ℕ) :
    s^(k+2) ∣ diff k (fun j => A*(f j*(inc f j * inc f j))) i := by
  have p := smooth_root e h (k+1)
  exact ((p.lower.mul (p.step.mul p.step)).scale A) k le_rfl i

#print axioms Smooth.inv
#print axioms smooth_root
#print axioms smooth_error

end ThreeCubesResearch.FiniteDiff

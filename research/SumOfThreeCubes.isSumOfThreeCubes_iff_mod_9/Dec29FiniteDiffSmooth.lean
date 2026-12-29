import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Discrete smoothness with respect to powers of one element in a commutative ring. -/
namespace ThreeCubesResearch.FiniteDiff

variable {R : Type} [CommRing R]

def inc (f : ℕ → R) (i : ℕ) := f (i+1) - f i

def diff : ℕ → (ℕ → R) → ℕ → R
  | 0,f => f
  | k+1,f => inc (diff k f)

theorem diff_step (k : ℕ) (f : ℕ → R) : diff (k+1) f = diff k (inc f) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg inc ih

theorem diff_add (k : ℕ) (f g : ℕ → R) (i : ℕ) :
    diff k (fun j => f j + g j) i = diff k f i + diff k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff,inc,ih]; ring

theorem diff_shift (k : ℕ) (f : ℕ → R) (i : ℕ) :
    diff k (fun j => f (j+1)) i = diff k f (i+1) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff,inc,ih]

theorem diff_mul (k : ℕ) (a : R) (f : ℕ → R) (i : ℕ) :
    diff k (fun j => a*f j) i = a*diff k f i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [diff,inc,ih]; ring

def Smooth (s : R) (n w : ℕ) (f : ℕ → R) : Prop :=
  ∀ k ≤ n, ∀ i, s^(k+w) ∣ diff k f i

namespace Smooth

variable {f g : ℕ → R} {s : R} {n a b : ℕ}

theorem start (s : R) (f : ℕ → R) : Smooth s 0 0 f := by
  intro k hk i
  rw [show k=0 by omega]
  simp

theorem lower (h : Smooth s (n+1) a f) : Smooth s n a f :=
  fun k hk => h k (by omega)

theorem step (h : Smooth s (n+1) a f) : Smooth s n (a+1) (inc f) := by
  intro k hk i
  rw [←diff_step,show k+(a+1) = k+1+a by omega]
  exact h (k+1) (by omega) i

theorem extend (h : Smooth s n (a+1) (inc f)) (h0 : ∀ i, s^a ∣ f i) :
    Smooth s (n+1) a f := by
  rintro (_|k) hk i
  · simpa only [zero_add,diff] using h0 i
  rw [diff_step,show k+1+a = k+(a+1) by omega]
  exact h k (by omega) i

theorem shift (h : Smooth s n a f) : Smooth s n a (fun i => f (i+1)) := by
  intro k hk i
  rw [diff_shift]
  exact h k hk (i+1)

theorem add (hf : Smooth s n a f) (hg : Smooth s n a g) :
    Smooth s n a (fun i => f i + g i) := by
  intro k hk i
  rw [diff_add]
  obtain ⟨u,hu⟩ := hf k hk i
  obtain ⟨v,hv⟩ := hg k hk i
  exact ⟨u+v,by rw [hu,hv,mul_add]⟩

theorem scale (h : Smooth s n a f) (t : R) : Smooth s n a (fun i => t*f i) := by
  intro k hk i
  rw [diff_mul]
  exact dvd_mul_of_dvd_right (h k hk i) _

theorem mul (hf : Smooth s n a f) (hg : Smooth s n b g) :
    Smooth s n (a+b) (fun i => f i*g i) := by
  induction n generalizing a b f g with
  | zero =>
    intro k hk i
    rw [show k=0 by omega,zero_add,pow_add,diff]
    simpa only [zero_add,diff] using mul_dvd_mul (hf 0 le_rfl i) (hg 0 le_rfl i)
  | succ n ih =>
    apply extend
    · have h₁ := ih hf.step hg.lower.shift
      have h₂ := ih hf.lower hg.step
      rw [show a+1+b=a+(b+1) by omega] at h₁
      rw [add_assoc]
      rw [show inc (fun i => f i*g i) =
          (fun i => inc f i * g (i+1) + f i * inc g i) from by funext i;unfold inc;ring]
      exact h₁.add h₂
    intro i
    rw [pow_add]
    simpa only [zero_add,diff] using
      mul_dvd_mul (hf 0 (by omega) i) (hg 0 (by omega) i)

end Smooth

#print axioms Smooth.mul

end ThreeCubesResearch.FiniteDiff

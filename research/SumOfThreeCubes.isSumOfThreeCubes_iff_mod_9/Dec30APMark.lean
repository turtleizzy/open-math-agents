import Dec30APStrong
import Mathlib.Data.Nat.Factorization.Defs

/-! An additive character on cube classes of nonzero signed integers. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

variable {f g : ℤ → ZMod 3} {x y : ℤ}

def Mark (f : ℤ → ZMod 3) := ∀ x y, x≠0 → y≠0 → f (x*y)=f x+f y

theorem Mark.add (u : Mark f) (v : Mark g) : Mark (fun x => f x+g x) := by
  intro a b i j
  simp only [u _ _ i j,v _ _ i j]
  ring

theorem Mark.sub (u : Mark f) (v : Mark g) : Mark (fun x => f x-g x) := by
  intro a b i j
  simp only [u _ _ i j,v _ _ i j]
  ring

theorem Mark.pow2 (u : Mark f) (z : x≠0) : f (x^2)=f x+f x := by rw [sq,u _ _ z z]

theorem Mark.cube (u : Mark f) (z : x≠0) : f (x^3)=0 := by
  rw [pow_succ,u _ _ (pow_ne_zero _ z) z,u.pow2 z]
  exact (show ∀ a : ZMod 3, a+a+a=0 by decide) _

theorem Mark.non (u : Mark f) (z : x≠0) (e : f x≠0) : Noncube x := by
  intro y h
  have d : (y.den:ℚ)≠0 := by exact_mod_cast y.den_ne_zero
  have l : y.num^3=x*(y.den:ℤ)^3 := by
    rw [←y.num_div_den,div_pow] at h
    exact_mod_cast (div_eq_iff (pow_ne_zero 3 d)).mp h
  have r : (y.den:ℤ)≠0 := by exact_mod_cast y.den_ne_zero
  have k : y.num≠0 := fun j => mul_ne_zero z (pow_ne_zero 3 r) (by rw [←l,j]; simp)
  have b := u.cube k
  rw [l,u _ _ z (pow_ne_zero _ r),u.cube r,add_zero] at b
  exact e b

theorem Mark.out (u : Mark f) (z : x≠0) (e : f x≠0)
    (h : ∀ a ∈ T, a≠0 ∧ f a=0) : Outside T x := by
  induction T generalizing x with
  | nil => exact u.non z e
  | cons a t ih =>
    obtain ⟨i,j⟩ := h a (by simp)
    have w : ∀ b ∈ t, b≠0 ∧ f b=0 := fun b y => h b (List.mem_cons_of_mem _ y)
    rw [Outside]
    refine ⟨ih z e w,ih (mul_ne_zero z i) ?_ w,ih (mul_ne_zero z (pow_ne_zero 2 i)) ?_ w⟩
    · simpa only [u _ _ z i,j,add_zero] using e
    simpa only [u _ _ z (pow_ne_zero 2 i),u.pow2 i,j,add_zero] using e

#print axioms Mark.out
end

end ThreeCubesResearch.AP

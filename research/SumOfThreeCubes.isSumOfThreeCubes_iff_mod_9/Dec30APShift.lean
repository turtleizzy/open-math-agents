import Dec30APSeparate

/-! One prescribed nonzero character value calibrates each other condition. -/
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

theorem Local.squared [Fact p.Prime] {a : ZMod p} (n : ¬Local p a) : ¬Local p (a^2) := by
  intro e
  have z : a≠0 := by rintro rfl; exact n ⟨0,by simp⟩
  exact n (Local.remove (pow_ne_zero 2 z) e ⟨a,by ring⟩)

def twist (f : ℤ → ZMod 3) (m x : ℤ) : ℤ :=
  if f x=0 then x else if f x+f m=0 then m*x else m^2*x

theorem twist_good (u : Mark f) (nz : m≠0) (v : f m≠0) (k : x≠0) :
    twist f m x≠0 ∧ f (twist f m x)=0 := by
  unfold twist
  split
  next h => exact ⟨k,h⟩
  next h =>
    split
    next l => exact ⟨mul_ne_zero nz k,by rw [u _ _ nz k,add_comm,l]⟩
    next l =>
      refine ⟨mul_ne_zero (pow_ne_zero 2 nz) k,?_⟩
      rw [u _ _ (pow_ne_zero 2 nz) k,u.pow2 nz]
      exact (show ∀ a b : ZMod 3, a≠0 → b≠0 → b+a≠0 → a+a+b=0 by decide) _ _ v h l

theorem twist_iff [Fact p.Prime] (n : ¬Local p m) (k : (x:ZMod p)≠0)
    (h : Local p (twist f m x)) : Local p x ↔ f x=0 := by
  unfold twist at h
  by_cases e : f x=0
  · simp only [if_pos e] at h
    simp [h,e]
  rw [if_neg e] at h
  refine ⟨fun i => ?_,fun v => (e v).elim⟩
  split at h
  · rw [Int.cast_mul] at h
    exact (n (Local.remove k i h)).elim
  rw [Int.cast_mul,Int.cast_pow] at h
  exact (Local.squared n (Local.remove k i h)).elim

#print axioms twist_iff
end

end ThreeCubesResearch.AP

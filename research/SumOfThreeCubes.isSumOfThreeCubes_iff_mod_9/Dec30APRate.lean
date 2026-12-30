import Dec30APStep

/-! Exact logarithmic coefficients for any finite set of simultaneous cubic residue requirements. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

def weight : List ℤ → ℝ
  | [] => 1
  | a::t => if Outside t a then weight t / 3 else weight t

theorem positive (T : List ℤ) : 0 < weight T := by
  induction T with
  | nil => simp [weight]
  | cons a t ih => rw [weight]; split <;> positivity

theorem absent (n : 0 ∉ T) (v : ¬Outside T m) : Rate (Event L T m) 0 := by
  apply zero_rate
  filter_upwards [dependent n v] with p h r
  obtain ⟨x,e⟩ := h r.1.1 r.2
  exact r.1.2.2 x e

theorem progress (h : 0< L) (i : 3 ∣ L) (n : 0 ∉ T) (v : Outside T m) :
    Rate (Event L T m) (weight T * (2/(3*(L.totient:ℝ)))) := by
  induction T generalizing m with
  | nil =>
    have e : Event L [] m=Detect L m := by funext p; simp [Event,Forced]
    simpa [e,weight] using progression h i v
  | cons a t ih =>
    have an : a≠0 := by intro e; apply n; simp [e]
    have tn : 0 ∉ t := fun w => n (List.mem_cons_of_mem _ w)
    rw [Outside] at v
    have l {u : ℝ} := step (u:=u) i v.1.non.ne an (ih tn v.1) (ih tn v.2.1) (ih tn v.2.2)
    rw [weight]
    split
    next x => exact (l (ih tn x)).same rfl (by ring)
    next x => exact (l (absent tn x)).same rfl (by ring)

#print axioms progress
end

end ThreeCubesResearch.AP

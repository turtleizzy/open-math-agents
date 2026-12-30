import Mathlib

/-! Periodic functions on pairs of integers and their finite means. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

abbrev Plane := ℕ × ℕ → ℝ

variable {p m n i j d q R : ℕ} {f g : Plane}

def Cycle (p : ℕ) (f : Plane) : Prop :=
  ∀ a b c d : ℕ, a ≡ c [MOD p] → b ≡ d [MOD p] → f (a,b)=f (c,d)

def box (m n : ℕ) (f : Plane) : ℝ :=
  ∑ a ∈ range m, ∑ b ∈ range n, f (a,b)

def mean (p : ℕ) (f : Plane) : ℝ := box p p f / (p:ℝ)^2

theorem Cycle.one (p : ℕ) : Cycle p 1 := by
  intros a b c d _ _
  rfl

theorem Cycle.extend (h : Cycle p f) (i : p ∣ m) : Cycle m f :=
  fun a b c d s t => h a b c d (s.of_dvd i) (t.of_dvd i)

theorem Cycle.mul (h : Cycle p f) (i : Cycle p g) : Cycle p (f*g) := by
  intro a b c d s t
  rw [Pi.mul_apply,Pi.mul_apply,h a b c d s t,i a b c d s t]

theorem Cycle.prod {T : Finset ℕ} {F : ℕ → Plane} (h : ∀ p ∈ T, Cycle p (F p)) :
    Cycle (∏ p ∈ T, p) (∏ p ∈ T, F p) := by
  intro a b c d s t
  rw [Finset.prod_apply, Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro p hp
  exact ((h p hp).extend (Finset.dvd_prod_of_mem id hp)) a b c d s t

theorem val_sum (p : ℕ) [NeZero p] (F : ℕ → ℝ) :
    ∑ x : ZMod p, F x.val = ∑ x ∈ range p, F x := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p => exact Fin.sum_univ_eq_sum_range F _

theorem val_box (p : ℕ) [NeZero p] (f : Plane) :
    ∑ x : ZMod p × ZMod p, f (x.1.val,x.2.val) = box p p f := by
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (val_sum p (fun a => ∑ b ∈ range p, f (a,b)))
  apply Finset.sum_congr rfl
  intro x _
  exact val_sum p (fun b => f (x.val,b))

theorem mean_one (hp : 0< p) : mean p 1=1 := by
  simp [mean,box]
  field_simp

#print axioms Cycle.prod
#print axioms val_box

end

end ThreeCubesResearch.Sieve

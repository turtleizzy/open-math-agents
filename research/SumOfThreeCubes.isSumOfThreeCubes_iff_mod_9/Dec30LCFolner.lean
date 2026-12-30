import Dec30LCDivisors

/-! From decay on translated finite samples to a single finite density test at every height. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

open RootBarrier
variable {c d r₀ : ℕ}

open Filter

variable {x y : ℕ}

/-- Uniform probabilities on finite sets. Only the primes outside 3n are used. -/
structure Folner (n : ℤ) (f : ℕ → Finset ℕ) : Prop where
  nonempty : ∀ i, (f i).Nonempty
  eligible : ∀ i, ∀ q ∈ f i, Eligible n q
  large : ∀ i, ∀ q ∈ f i, i ≤ q
  shifts : ∀ p, p.Prime → Eligible n p →
    ∀ k : ℕ, ∀ᶠ i in atTop, k*(lost p (f i)).card ≤ (f i).card

/-- A single consequence of decay of the joint separation event. -/
def Sparse (n : ℤ) (T : ℕ → Vec) :=
  ∀ m : ℕ, ∀ f : ℕ → Finset ℕ, Folner n f →
    ∀ᶠ i in atTop, 4*(∑ q ∈ f i, away n T m q) < (f i).card

theorem samples_folner {r : ℕ → ℕ} (e : ∀ i, Eligible n (r i)) (l : ∀ i, i ≤ r i) :
    Folner n (fun i => samples (build n i) (r i)) := by
  constructor
  · intro i
    exact image_nonempty.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(build_eligible n i).pos.ne'⟩⟩
  · exact fun i q h => (samples_ok (build_eligible n i) (e i) h).1
  · exact fun i q h => (l i).trans (samples_ok (build_eligible n i) (e i) h).2
  intro p hp y k
  filter_upwards [eventually_ge_atTop p,eventually_ge_atTop k] with i pi ki
  exact (Nat.mul_le_mul_right _ ki).trans
    (lost_count (e i).pos hp (build_divides y pi))

theorem Sparse.density (s : Sparse n T) : Density n T := by
  intro m
  by_contra! bad
  have z : ∀ i, ∃ r : ℕ, Eligible n r ∧ i ≤ r ∧
      (samples (build n i) r).card ≤ 4*(∑ q ∈ samples (build n i) r, away n T m q) := by
    intro i
    let A := samples (build n i) 1
    have v : Eligible n 1 := ⟨by decide,Nat.coprime_one_left _⟩
    have a (y) (u : y ∈ A) := (samples_ok (build_eligible n i) v u).1
    obtain ⟨r,h,j,k⟩ := bad A i a
    have w : samples (build n i) r = A.image (fun y => y*r) := by
      simp [A,samples,image_image,Function.comp_def]
    have inj : Function.Injective (fun y : ℕ => y*r) := fun _ _ e => mul_right_cancel₀ h.pos.ne' e
    refine ⟨r,h,j,?_⟩
    rw [w,card_image_of_injOn inj.injOn,sum_image inj.injOn]
    exact k
  choose r e l u using z
  obtain ⟨i,h⟩ := (s m _ (samples_folner e l)).exists
  exact h.not_ge (u i)

theorem represents_of_sparse (row : Row n T) (slow : Slow 1 3 T) (s : Sparse n T) :
    IsSumOfThreeCubes n := represents_of_density row slow s.density

#print axioms samples_folner
#print axioms Sparse.density
#print axioms represents_of_sparse

end
end ThreeCubesResearch.LC

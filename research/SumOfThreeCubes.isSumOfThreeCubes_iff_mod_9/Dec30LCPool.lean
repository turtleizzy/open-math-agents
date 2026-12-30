import Dec30LCTable

/-! Summing a single interval estimate over all other primes in the cube. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def flags (n : ℤ) (T : ℕ → Vec) (m q : ℕ) : ℕ :=
  if Good n T (height m) q then 1 else 0

def Supply (S : Finset ℕ) (m : ℕ) : Prop :=
  ∃ D ⊆ S, Band D (width m) ∧ D.card = 2^pool m

theorem total_one (S : Finset ℕ) (b : ℕ) :
    total S b (fun _ => 1) = S.powerset.card := by simp [total]

theorem total_flags (n : ℤ) (T : ℕ → Vec) (m b : ℕ) (S : Finset ℕ) :
    total S b (flags n T m) = (activeTests n T b (height m) S).card := by
  unfold total flags activeTests
  rw [card_filter]

theorem global_count (row : Row n T) (bp : 0 < b) (pr : primes S)
    (s : Supply S m) (p : 65536 ≤ m) :
    weight m * total S b (flags n T m) ≤
      2^budget m * S.powerset.card +
      2^budget m * (2^rate (2*m) * total S b (flags n T (2*m))) +
      total S b (clipped n T m) := by
  obtain ⟨D,l,a,d⟩ := s
  rw [←total_one S b,total_split b l (flags n T m),total_split b l (fun _ => 1),
    total_split b l (flags n T (2*m)),total_split b l (clipped n T m)]
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro I v
  have w : 0 < modAt b I :=
    modAt.pos bp (pr.subset ((mem_powerset.mp v).trans sdiff_subset))
  rw [total_flags,total_flags,total_one]
  exact local_count row w a d p

#print axioms global_count

end
end ThreeCubesResearch.LC

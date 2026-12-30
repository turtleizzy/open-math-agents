import Dec30HAGridBlock

/-! A balanced product of prime blocks, with large common divisors across each edge. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {L : ℕ} {x y : Point} {s t : Finset ℕ}

variable {p : ℕ → Table}
def modGrid (m L : ℕ) (p : ℕ → Table) (x y : Point) :=
  ∏ i ∈ range m, block m L (p i) x y

def cost (m : ℕ) (p : ℕ → Table) := ∏ i ∈ range m, overhead m (p i)

structure GoodGrid (m : ℕ) (p : ℕ → Table) : Prop where
  prime : ∀ i < m, Primes m (p i)
  separate : ∀ i < m, ∀ j < m, ∀ s ∈ corners m, ∀ t ∈ corners m, s ≠ t → p i s ≠ p j t

theorem modGrid_comm (m L : ℕ) (p : ℕ → Table) (x y : Point) :
    modGrid m L p x y = modGrid m L p y x :=
  prod_congr rfl fun _ _ => block_comm ..

theorem modGrid_dvd (m L : ℕ) (p : ℕ → Table) (x y : Point) :
    modGrid m L p x y ∣ modGrid m L p x x :=
  prod_dvd_prod_of_dvd _ _ (fun _ _ => block_dvd ..)

theorem modGrid_upper (m L : ℕ) (p : ℕ → Table) (x : Point) :
    modGrid m L p x x ≤ (2^L)^m := by
  have e : modGrid m L p x x ≤ ∏ _ ∈ range m,(2:ℕ)^L :=
    prod_le_prod' fun _ _ => block_upper ..
  simpa using e

theorem GoodGrid.pos (h : GoodGrid m p) (L : ℕ) (x y : Point) : 0 < modGrid m L p x y :=
  prod_pos fun _ e => (h.prime _ (mem_range.mp e)).pos L x y

theorem GoodGrid.cost_pos (h : GoodGrid m p) : 0 < cost m p :=
  prod_pos fun _ e => (h.prime _ (mem_range.mp e)).overhead

theorem GoodGrid.lower (h : GoodGrid m p) (e : Near m x y) :
    (2^L)^m ≤ cost m p * modGrid m L p x y := by
  unfold cost modGrid
  rw [←prod_mul_distrib]
  have l : (2^L)^m = ∏ _ ∈ range m,(2:ℕ)^L := by simp
  rw [l]
  exact prod_le_prod' fun _ t => (h.prime _ (mem_range.mp t)).lower e

theorem GoodGrid.disjoint (h : GoodGrid m p) (u : i < m) (z : x i = 0) (g : y i = L) :
    (modGrid m L p x x).Coprime (modGrid m L p y y) := by
  apply Nat.Coprime.prod_left
  intro a e
  apply Nat.Coprime.prod_right
  intro b t
  have c := mem_range.mp e
  have d := mem_range.mp t
  exact (h.prime _ c).opposite (h.prime _ d) u z g (h.separate a c b d)

theorem identical (x : Point) (m : ℕ) : Near m x x := fun _ _ => by omega

#print axioms GoodGrid.lower
#print axioms GoodGrid.disjoint

end
end ThreeCubesResearch.HA.Grid

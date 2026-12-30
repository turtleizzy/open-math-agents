import Dec30LCStart

/-! The extra prime starts the iteration. Its short lifts all descend to the same triple. -/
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

def candidates (n : ℤ) (T : ℕ → Vec) (m b : ℕ) (P : Finset ℕ) :=
  P.filter fun p => Good n T (height m) (b*p)

theorem seed_count (row : Row n T) (no : ¬ IsSumOfThreeCubes n)
    (bp : 0 < b) (pr : primes P) (small : ∀ p ∈ P, p ≤ 2^u)
    (size : k+u ≤ height m) (apart : Apart n T k b)
    (cost : 3*(b:ℤ)^4+|n| ≤ 2^L) :
    (∑ p ∈ P, flags n T m (b*p)) ≤ L := by
  have h : (∑ p ∈ P, flags n T m (b*p)) = (candidates n T m b P).card := by
    simp only [candidates,flags,card_filter]
  rw [h]
  let I := candidates n T m b P
  have sub : I ⊆ P := filter_subset _ _
  have each : ∀ p ∈ I, ∃ X, Hit n T b X ∧ Tiny k b X ∧ (p:ℤ) ∣ cube X-n := by
    intro p hp
    obtain ⟨r,X,a,c⟩ := mem_filter.mp hp
    refine ⟨X,Hit.down row a (Nat.mul_pos bp (pr _ r).pos) (dvd_mul_right _ _),
      c.project (small _ r) size,?_⟩
    exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)).trans
      ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans a.target)
  rcases I.eq_empty_or_nonempty with i|⟨p,hp⟩
  · change I.card ≤ L
    simp [i]
  obtain ⟨X,a,c,_⟩ := each p hp
  have nz : cube X-n ≠ 0 := fun h => no ⟨X 0,X 1,X 2,(sub_eq_zero.mp h).symm⟩
  apply prime_count (show primes I from fun x s => pr x (sub s)) nz (c.cubic.trans cost)
  intro y hy
  obtain ⟨Y,d,f,g⟩ := each y hy
  rwa [apart X Y a d c f]

#print axioms seed_count

end
end ThreeCubesResearch.LC

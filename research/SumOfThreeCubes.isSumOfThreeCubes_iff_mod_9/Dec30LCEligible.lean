import Dec30LCCost

/-! Avoiding the primes of three times the signed level and fitting every vertex into the interval. -/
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

set_option exponentiation.threshold 1400100

def excluded (n : ℤ) := (3*n.natAbs).primeFactors

structure Eligible (n : ℤ) (q : ℕ) : Prop where
  pos : 0 < q
  good : q.Coprime (3*n.natAbs)

theorem Eligible.mul (x : Eligible n p) (y : Eligible n q) :
    Eligible n (p*q) := ⟨Nat.mul_pos x.pos y.pos,x.good.mul_left y.good⟩

theorem eligible_prime (ne : n ≠ 0) (hp : p.Prime) (w : p ∉ excluded n) :
    Eligible n p :=
  ⟨hp.pos,hp.coprime_iff_not_dvd.mpr fun d => w (Nat.mem_primeFactors.mpr
    ⟨hp,d,by have := Int.natAbs_pos.mpr ne; omega⟩)⟩

theorem eligible_bonus (ne : n ≠ 0) (i : p ∈ bonus a (excluded n)) :
    Eligible n p := eligible_prime ne (bonus_spec i).1 (bonus_spec i).2.2

theorem eligible_mod (ne : n ≠ 0) (h : Eligible n d) (v : I ⊆ bits a (excluded n)) :
    Eligible n (modAt d I) := by
  have f (p) (i : p ∈ I) := eligible_prime ne (primes_cube _ _ p (v i)) (mem_sdiff.mp (v i)).2
  exact h.mul ⟨prod_pos fun p i => (f p i).pos,
    (Nat.Coprime.prod_right fun p i => (f p i).good.symm).symm⟩

theorem Scale.interval (g : Scale a b) (lo : 2^(660*b) ≤ d) (hi : d ≤ 2^(663*b))
    (s : I ⊆ bits a E) : 2^(660*b) ≤ modAt d I ∧ modAt d I ≤ 2^(670*b) := by
  have pr : primes (bits a E) := primes_cube _ _
  have j : 0 < ∏ p ∈ I, p := prod_pos fun p i => (pr p (s i)).pos
  refine ⟨lo.trans (Nat.le_mul_of_pos_right _ j),(Nat.mul_le_mul hi (g.product s)).trans ?_⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Scale.bonus (g : Scale a b) (i : p ∈ bonus a E) : p ≤ 2^b :=
  (bonus_spec i).2.1.trans (Nat.pow_le_pow_right (by decide) g.allowance.2.2)

#print axioms eligible_mod
#print axioms Scale.interval

end
end ThreeCubesResearch.LC

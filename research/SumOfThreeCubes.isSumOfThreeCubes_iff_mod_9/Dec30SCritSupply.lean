import Dec30SCritBlock

/-! The elementary lcm estimate supplies every required prime block.
The ambient cube may omit any fixed finite set of primes. -/
namespace ThreeCubesResearch.SCrit.Dyadic
open Finset

variable {n N : ℕ} {B : Bits}

def limit (n : ℕ) : ℕ := 2^(n^2+n)
def cubeSet (N : ℕ) (B : Bits) := (limit N).primesLE \ B

theorem primes_cube (N : ℕ) (B : Bits) : Primes (cubeSet N B) :=
  fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1

theorem lcm_count (Y : ℕ) (hy : 0 < Y) :
    2^Y ≤ (Y+1)*Y^(#Y.primesLE) := by
  apply (Chebyshev.two_pow_le_mul_lcmUpto _).trans
  apply Nat.mul_le_mul_left
  rw [Nat.lcmUpto_eq_prod_pow_log,← Finset.prod_const]
  exact Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self _ hy.ne'

theorem prime_count (s : ℕ) :
    2^s ≤ s + 1 + s * #((2^s : ℕ).primesLE) := by
  let Y := (2:ℕ)^s
  have h : Y+1 ≤ 2^(s+1) := by
    rw [pow_succ]
    unfold Y
    have := Nat.two_pow_pos s
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  rw [pow_add, pow_mul]
  exact (lcm_count Y (Nat.two_pow_pos _)).trans (Nat.mul_le_mul_right _ h)

theorem room (h : 16 ≤ n) : 8*(n^2+n+1) ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem count_supply (h : 16 ≤ n) : 3 * dim n ≤ #(limit n).primesLE := by
  by_contra! small
  have y : 2^(n^2+n) ≤ n^2+n+1 + (n^2+n) * #(limit n).primesLE :=
    prime_count _
  rw [pow_add] at y
  have z : dim n * (8*(n^2+n+1)) ≤ n^2+n+1 + (n^2+n)*#(limit n).primesLE :=
    (Nat.mul_le_mul_left (dim n) (room h)).trans y
  have x := Nat.mul_le_mul_left (n^2+n) small.le
  have u : 1 ≤ dim n := Nat.two_pow_pos _
  nlinarith [Nat.mul_le_mul_right (n^2+n+1) u]

theorem block_exists (h : 16 ≤ n) (e : n ≤ N) (b : #B ≤ dim n) :
    ∃ S ⊆ cubeSet N B, Block S n := by
  let A := (limit n).primesLE
  let R := range (dim n) ∪ B
  have ra : #R ≤ dim n + #B := (card_union_le _ _).trans (by rw [card_range])
  have rem : dim n ≤ #(A \ R) := by
    have k : 3*dim n ≤ #A := count_supply h
    have t : #(A ∩ R) ≤ #R := card_le_card inter_subset_right
    have d := card_sdiff_add_card_inter A R
    omega
  have z : 0 < #(powersetCard (dim n) (A \ R)) := by
    rw [card_powersetCard]
    exact Nat.choose_pos rem
  obtain ⟨S,hS⟩ := card_pos.mp z
  obtain ⟨s,c⟩ := mem_powersetCard.mp hS
  refine ⟨S,?_,c,?_⟩
  · intro p hp
    obtain ⟨a,k⟩ := mem_sdiff.mp (s hp)
    obtain ⟨d,r⟩ := Nat.mem_primesLE.mp a
    have l : limit n ≤ limit N := Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (Nat.pow_le_pow_left e 2) e)
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨d.trans l,r⟩,fun z => k (mem_union_right _ z)⟩
  · intro p hp
    obtain ⟨a,k⟩ := mem_sdiff.mp (s hp)
    have q : dim n ≤ p := le_of_not_gt fun z => k (mem_union_left _ (mem_range.mpr z))
    have w : p ≤ limit n := Nat.le_of_mem_primesLE a
    unfold dim at q
    unfold limit at w
    exact ⟨by exact_mod_cast q,by exact_mod_cast w⟩

#print axioms prime_count
#print axioms count_supply
#print axioms block_exists

end ThreeCubesResearch.SCrit.Dyadic

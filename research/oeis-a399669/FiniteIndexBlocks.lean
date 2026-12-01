import FiniteWitnessCover
import A399669OddSieve

namespace A399669.FiniteWitness
open Nat A399669.OddSieve

def blockStart (b : ℕ) := 106+200000*b
def blockBase (b : ℕ) := blockStart b-745
def blockWidth (b : ℕ) := blockStart b+200000-blockBase b

/-- Odd coordinate r represents the summand 2r+1. The checks consider all
such primes up to 1489, with an extra position for the preceding partner. -/
def checkedBlock (b : ℕ) : Prop :=
  let S := blockStart b
  let B := blockBase b
  let W := blockWidth b
  let T := (2^200000-1) <<< (S-B)
  T &&& addCandidates (quietBits W (primeMask B W)) (List.range 745)=T

instance (b : ℕ) : Decidable (checkedBlock b) := inferInstanceAs (Decidable (_=_))

theorem of_checked_block {b n : ℕ} (hb : checkedBlock b)
    (hn : blockStart b ≤ n) (hN : n < blockStart b+200000) :
    ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime := by
  have hB : blockBase b ≤ blockStart b := Nat.sub_le ..
  exact block_sound (blockBase b) (blockStart b) 200000 (blockWidth b) (primeMask (blockBase b) (blockWidth b))
    (List.range 745) hB (by unfold blockWidth;omega) (fun _ h => primeMask_spec h) hb n hn hN

theorem of_checked_prefix (k : ℕ) (h : ∀ b<k,checkedBlock b) :
    ∀ n : ℕ, 105<n → n≤105+200000*k →
      ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime := by
  intro n hn hu
  let b := (n-106)/200000
  have hb : b<k := by dsimp [b];omega
  apply of_checked_block (h b hb)
  · dsimp [blockStart,b];omega
  · dsimp [blockStart,b];omega

end A399669.FiniteWitness
#print axioms A399669.FiniteWitness.of_checked_prefix

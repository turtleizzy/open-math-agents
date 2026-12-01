import Mathlib

namespace A399669.FiniteWitness
open Nat

/-- The bit at j represents an odd prime whose predecessor two units earlier
is composite or one. Bit zero is discarded because its predecessor is outside
the available array. -/
def quietBits (length primes : ℕ) := primes &&& (((2^length-1) ^^^ primes) <<< 1)

def addCandidates (quiet : ℕ) : List ℕ → ℕ
  | [] => 0
  | r::rs => if (2*r+1).Prime then (quiet <<< r) ||| addCandidates quiet rs else addCandidates quiet rs

theorem candidate_of_bit (quiet : ℕ) (rs : List ℕ) (i : ℕ) (hi : (addCandidates quiet rs).testBit i=true) :
    ∃ r, (2*r+1).Prime ∧ r ≤ i ∧ quiet.testBit (i-r)=true := by
  induction rs with
  | nil => simp [addCandidates] at hi
  | cons r rs ih =>
    by_cases hp : (2*r+1).Prime
    · simp only [addCandidates,if_pos hp,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
        Bool.and_eq_true,decide_eq_true_eq] at hi
      rcases hi with h | h
      · exact ⟨r,hp,h⟩
      · exact ih h
    · exact ih (by simpa only [addCandidates,if_neg hp] using hi)

theorem quiet_of_bit (base length primes j : ℕ) (hj : j<length)
    (hspec : ∀ i < length,primes.testBit i=true ↔ (2*(base+i)+1).Prime)
    (h : (quietBits length primes).testBit j=true) :
    0 < j ∧ (2*(base+j)+1).Prime ∧ ¬(2*(base+(j-1))+1).Prime := by
  simp only [quietBits,Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hcur,hj1,hprev⟩ := h
  have hj' : j-1<length := by omega
  refine ⟨by omega,(hspec j hj).1 hcur,?_⟩
  intro hp
  have hb := (hspec _ hj').2 hp
  simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hj',hb] at hprev

/-- One mask inclusion certifies the literal catalogue predicate at each
index in a consecutive block. The prime-coordinate origin can lie below the
block so that witnesses may use primes before its first index. -/
theorem block_sound (base start length width primes : ℕ) (rs : List ℕ)
    (hbase : base ≤ start) (hwidth : start+length ≤ base+width)
    (hspec : ∀ i < width,primes.testBit i=true ↔ (2*(base+i)+1).Prime)
    (hcover : let T := (2^length-1) <<< (start-base)
              T &&& addCandidates (quietBits width primes) rs=T)
    (n : ℕ) (hlo : start ≤ n) (hhi : n<start+length) :
    ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime := by
  let i := n-base
  let T := (2^length-1) <<< (start-base)
  have ht : T.testBit i=true := by
    simp only [T,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
    dsimp [i]
    omega
  have he := congrArg (fun v : ℕ => v.testBit i) hcover
  change (T &&& addCandidates (quietBits width primes) rs).testBit i=T.testBit i at he
  rw [Nat.testBit_and,ht,Bool.true_and] at he
  obtain ⟨r,hr,hrle,hq⟩ := candidate_of_bit _ _ _ he
  have hi : i<width := by dsimp [i];omega
  obtain ⟨hj,hprime,hnot⟩ := quiet_of_bit base width primes (i-r) (by omega) hspec hq
  dsimp [i] at *
  refine ⟨2*r+1,hr,by omega,?_,?_⟩
  · rwa [show 2*n-(2*r+1)=2*(base+(n-base-r-1))+1 by omega]
  · rwa [show 2*n+2-(2*r+1)=2*(base+(n-base-r))+1 by omega]

end A399669.FiniteWitness
#print axioms A399669.FiniteWitness.block_sound

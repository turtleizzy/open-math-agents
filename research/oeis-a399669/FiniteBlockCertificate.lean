import FiniteIndexBlocks

/-! Replace a block's computed odd-prime mask by a certified literal, sharing
one sufficiently long prime-divisor table between all blocks. -/
namespace A399669.FiniteWitness
open A399669.OddSieve

/-- OR all shifts in a list whose primality tests have already been settled. -/
def shiftUnion (quiet : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => (quiet <<< r) ||| shiftUnion quiet rs

theorem addCandidates_filter (quiet : ℕ) (rs : List ℕ) :
    addCandidates quiet rs = shiftUnion quiet (rs.filter fun r => decide (2*r+1).Prime) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases hp : (2*r+1).Prime <;> simp [addCandidates,shiftUnion,hp,ih]

theorem rangeCandidates_eq_divisors :
    (List.range 745).filter (fun r => decide (2*r+1).Prime) = divisorCoords 1489 := by
  unfold divisorCoords
  change (List.range 745).filter _ = (List.range 745).filter _
  apply List.filter_congr
  intro r hr
  have hr' := List.mem_range.1 hr
  have hf := GoldbachFinite.prime_test_spec (N:=1489) (i:=2*r+1) (by omega)
  by_cases hp : (2*r+1).Prime
  · have hpos : 0<r := by have := hp.two_le;omega
    simp [hp,hpos,hf.2 hp]
  · have ht : GoldbachFinite.primeTest (GoldbachFinite.sieve 1489) (2*r+1) = false :=
      Bool.eq_false_iff.2 fun ht => hp (hf.1 ht)
    simp [hp,ht]

private lemma maskFrom_out (lo len : ℕ) (ds : List ℕ) {j : ℕ} (hj : len≤j) :
    (primeMaskFrom lo len ds).testBit j=false := by
  simp [primeMaskFrom,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,hj.not_gt]

theorem primeMask_eq_common {lo len b : ℕ} (hb : (2*(lo+len)+1).sqrt≤b) :
    primeMask lo len=primeMaskFrom lo len (divisorCoords b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<len
  · have h := (primeMask_spec (lo:=lo) hj).trans (primeMaskFrom_common hj hb).symm
    revert h
    cases (primeMask lo len).testBit j <;> cases (primeMaskFrom lo len (divisorCoords b)).testBit j <;> decide
  · exact (maskFrom_out lo len _ (by omega)).trans (maskFrom_out lo len _ (by omega)).symm

theorem checkedBlock_of_mask {b bound bits : ℕ} {ds : List ℕ} (hc : divisorCoords bound=ds)
    (hB : (2*(blockBase b+blockWidth b)+1).sqrt≤bound)
    (hb : primeMaskFrom (blockBase b) (blockWidth b) ds=bits)
    (hcover : let T := (2^200000-1) <<< (blockStart b-blockBase b)
              T &&& addCandidates (quietBits (blockWidth b) bits) (List.range 745)=T) : checkedBlock b := by
  unfold checkedBlock
  dsimp only
  rw [primeMask_eq_common hB,hc,hb]
  exact hcover

end A399669.FiniteWitness
#print axioms A399669.FiniteWitness.checkedBlock_of_mask

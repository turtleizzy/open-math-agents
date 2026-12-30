import Dec30SCritPrimeBand
import Dec30SCritSetup
import Dec30LCPool

/-! A dyadic interval contains enough primes for the affine counting
argument, even after excluding the exceptional primes. -/
namespace ThreeCubesResearch.SCrit.Dyadic
open Finset
variable {m s N : ℕ} {B S : Bits}

theorem strip_size (h : 16 ≤ s) :
    2*2^s ≤ #(strip (2^(2*s))) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*(2*s+1) by positivity)
  apply le_trans _ (prime_strip_count (by omega))
  rw [← mul_assoc, two_mul s,pow_add 2 s]
  exact Nat.mul_le_mul_right _ (by nlinarith [room h])

theorem enough_strip (h : 16 ≤ s) (few : #B ≤ 2^s) :
    2^s ≤ #(strip (2^(2*s)) \ B) := by
  have a : #(strip (2^(2*s)) ∩ B) ≤ #B := card_le_card inter_subset_right
  have b := card_sdiff_add_card_inter (strip (2^(2*s))) B
  have t := strip_size h
  omega

theorem lc_supply (h : 65536 ≤ m) (top : 16*m ≤ N) (few : #B ≤ 2^(m^2))
    (all : cubeSet N B ⊆ S) : LC.Supply S m := by
  have k : 16 ≤ LC.pool m := by unfold LC.pool; nlinarith
  have e : LC.width m = 2*LC.pool m := by unfold LC.width LC.pool; ring
  have w : LC.width m + 1 ≤ N^2+N := by
    unfold LC.width
    linarith [Nat.pow_le_pow_left top 2]
  have f : #B ≤ 2^(LC.pool m) := few.trans (Nat.pow_le_pow_right (by decide)
    (by unfold LC.pool; omega))
  have l : 2^(LC.pool m) ≤ #(strip (2^(LC.width m)) \ B) := by
    rw [e]
    exact enough_strip k f
  have z : 0 < #(powersetCard (2^(LC.pool m)) (strip (2^(LC.width m)) \ B)) := by
    rw [card_powersetCard]
    exact Nat.choose_pos l
  obtain ⟨D,hD⟩ := card_pos.mp z
  obtain ⟨d,c⟩ := mem_powersetCard.mp hD
  have band : LC.Band D (LC.width m) := by
    have u (p) (hp : p ∈ D) := mem_strip.mp (mem_sdiff.mp (d hp)).1
    refine ⟨fun p hp => (u p hp).1,fun p hp => (u p hp).2.1.le,fun p hp => ?_⟩
    rw [pow_succ']
    exact (u p hp).2.2
  refine ⟨D,?_,band,c⟩
  intro p hp
  exact all (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(band.high p hp).trans
    (Nat.pow_le_pow_right (by decide) w),band.pr p hp⟩,(mem_sdiff.mp (d hp)).2⟩)

#print axioms strip_size
#print axioms enough_strip
#print axioms lc_supply

end ThreeCubesResearch.SCrit.Dyadic

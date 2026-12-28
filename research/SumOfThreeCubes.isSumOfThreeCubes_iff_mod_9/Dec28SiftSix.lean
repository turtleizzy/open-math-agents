import Dec28SiftHit
import Dec28FractionRealize
import Mathlib.Algebra.Polynomial.Roots

/-! Bound the six forbidden classes and translate them to the integer parameter. -/
namespace ThreeCubesResearch.IntervalSift

open Polynomial Finset CubicBalance
variable {p : ℕ} {K : ℤ}

noncomputable def bad (n K b : ℤ) : Forbidden := fun p =>
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    univ.filter fun x : ZMod p => (1+K*x)^6= -(27*(n:ZMod p)^2*b^6)
  else ∅

theorem bad_mem (hp : p.Prime) (n K b x : ℤ) :
    (x:ZMod p) ∈ bad n K b p ↔ (p:ℤ)∣mass n (1+K*x) b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [bad,dif_pos hp,mem_filter,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [mass,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    mem_univ,true_and,add_eq_zero_iff_eq_neg]

theorem bad_card (hp : p.Prime) (h : ¬(p:ℤ)∣K) (n b : ℤ) :
    (bad n K b p).card≤6 := by
  have : Fact p.Prime := ⟨hp⟩
  have ne : (K:ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  let v : ZMod p := -(27*(n:ZMod p)^2*b^6)
  have z : (nthRootsFinset 6 v).card≤6 := by
    rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots ..)
  apply le_trans _ z
  apply card_le_card_of_injOn (fun x : ZMod p => 1+K*x)
  · intro x hx
    rw [mem_coe,bad,dif_pos hp,mem_filter] at hx
    exact (mem_nthRootsFinset (by decide) v).mpr hx.2
  intro x _ y _ e
  exact mul_left_cancel₀ ne (add_left_cancel e)

#print axioms bad_mem
#print axioms bad_card

end ThreeCubesResearch.IntervalSift

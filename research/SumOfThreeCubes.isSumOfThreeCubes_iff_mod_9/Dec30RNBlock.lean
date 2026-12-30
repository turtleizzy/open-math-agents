import Dec30RNLaw

/-! Exact averaging of products over a complete interval. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {ι : Type} {p : ι → ℕ} [∀ i, NeZero (p i)] {s : Finset ι}
variable {D Y : ℕ} {x y z : ℤ}


def block (a : ℤ) (n : ℕ) := Ico a (a+n)

theorem block_card (a : ℤ) (n : ℕ) : (block a n).card = n := by
  rw [block,Int.card_Ico]; omega

theorem bij (pair : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (s : Finset ι) (a : ℤ) :
    Function.Bijective (fun x : block a (∏ i ∈ s, p i) =>
        fun i : s => (x.val:ZMod (p i.val))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro u v h
    have d : (↑(∏ i ∈ s, p i):ℤ) ∣ v.val - u.val := by
      rw [Nat.cast_prod]
      apply prod_dvd_of_coprime
      · intro i _ j _ e
        change IsCoprime (p i:ℤ) (p j:ℤ)
        rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
        exact pair e
      intro i hi
      exact ((ZMod.intCast_eq_intCast_iff ..).mp (congrFun h ⟨i,hi⟩)).dvd
    have e := mem_Ico.mp u.property
    have f := mem_Ico.mp v.property
    apply Subtype.ext
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega))).symm
  rw [Fintype.card_coe,block_card,Fintype.card_pi]
  simp_rw [ZMod.card]
  exact prod_subtype _ (fun _ => Iff.rfl) _

theorem block_crt (pair : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (s : Finset ι) (a : ℤ) (f : ∀ i, ZMod (p i) → ℝ) :
    ∑ x ∈ block a (∏ i ∈ s, p i), ∏ i ∈ s, f i x =
      ∏ i ∈ s, ∑ y, f i y := by
  rw [← sum_attach,prod_subtype s (fun _ => Iff.rfl) (fun i => ∑ y, f i y)]
  rw [Fintype.prod_sum (fun i : s => f i.val)]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (bij pair s a)) _ _ fun x => ?_
  exact prod_subtype _ (fun _ => Iff.rfl) _

#print axioms block_crt

end
end ThreeCubesResearch.RN

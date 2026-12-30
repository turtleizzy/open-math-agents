import Dec30RNExpansion

/-! A uniform box estimate independent of the number of prime factors. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {ι : Type} {p : ι → ℕ} [∀ i, NeZero (p i)] {s : Finset ι}
variable {D Y : ℕ} {x y z : ℤ}


variable {e : ∀ i, Trip (ZMod (p i)) → ℝ}
variable (pair : Pairwise fun i j => Nat.Coprime (p i) (p j))
variable (law : ∀ i, Law (p i) (e i))

variable {t : Finset ι}

include law in
theorem positive (s : Finset ι) (v : Trip ℤ) : 0 ≤ density s e v :=
  prod_nonneg fun i _ => (law i).pos _

include law in
theorem crude (s : Finset ι) (v : Trip ℤ) : density s e v ≤ 25^s.card := by
  apply (prod_le_prod (s:=s) (fun i _ => (law i).pos (v.1,v.2.1,v.2.2))
    (fun i _ => show 1+e i (v.1,v.2.1,v.2.2) ≤ (25:ℝ) by
      linarith [(le_abs_self _).trans ((law i).abs (v.1,v.2.1,v.2.2))])).trans_eq
  rw [prod_const]

theorem at_most (y : 1 < Y) (size : (∏ i ∈ s,p i) ≤ Y^12)
    (st : t ⊆ s) (large : ∀ i ∈ t, Y < p i^2) : t.card ≤ 24 := by
  have d : (∏ i ∈ t,p i) ≤ ∏ i ∈ s,p i := by
    rw [←prod_sdiff st]
    exact Nat.le_mul_of_pos_left _ (prod_pos' _)
  have k : Y^t.card ≤ Y^24 := calc
    _ = ∏ _i ∈ t, Y := by rw [prod_const]
    _ ≤ ∏ i ∈ t, (p i)^2 := prod_le_prod' fun _ h => (large _ h).le
    _ = (∏ i ∈ t, p i)^2 := prod_pow ..
    _ ≤ (Y^12)^2 := Nat.pow_le_pow_left (d.trans size) _
    _ = _ := (pow_mul _ 12 2).symm
  by_contra! u
  exact (Nat.pow_lt_pow_right y u).not_ge k

include pair law in
theorem estimate (a : ℤ) (y : 1 < Y) (small : (48^s.card)^4 ≤ Y)
    (size : (∏ i ∈ s,p i) ≤ Y^12) :
    ∑ v ∈ region a Y, density s e v ≤ (25:ℝ)^24 * (9*(Y:ℝ)^3) := by
  let t := s.filter fun i => p i^2 ≤ Y
  have sub : t ⊆ s := filter_subset _ _
  have u : (s \ t).card ≤ 24 := at_most y size sdiff_subset fun i e => by
    obtain ⟨si,ni⟩ := mem_sdiff.mp e
    exact lt_of_not_ge (fun f => ni (mem_filter.mpr ⟨si,f⟩))
  have b (v : Trip ℤ) : density s e v ≤ 25^24*density t e v := by
    rw [show density s e v = density (s \ t) e v * density t e v from
      (prod_sdiff sub).symm]
    exact mul_le_mul_of_nonneg_right ((crude law _ v).trans
      (pow_le_pow_right₀ (by norm_num) u)) (positive law _ _)
  apply (sum_le_sum fun v (_ : v ∈ region a Y) => b v).trans
  rw [← mul_sum]
  have k : (48^t.card)^4 ≤ Y :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (card_le_card sub)) _).trans small
  exact mul_le_mul_of_nonneg_left (expansion pair law a (by omega) k
    (fun _ h => (mem_filter.mp h).2)) (by positivity)

#print axioms estimate

end
end ThreeCubesResearch.RN

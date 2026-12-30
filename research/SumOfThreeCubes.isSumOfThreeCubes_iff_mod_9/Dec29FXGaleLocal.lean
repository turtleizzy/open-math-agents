import Dec29FXGaleMap

/-! Local multiplicities for the reciprocal quintics over arbitrary commutative rings. -/

namespace ThreeCubesResearch.FX.Gale

open Finset
variable {A : Type*} [CommSemiring A] {P : Columns A} {d : Six A}
  {x : Three A} {a q : A} {i : Fin 6}

theorem m_five (h : ∀ j, j ≠ i → q ∣ d j) : q^5 ∣ ∏ j, d j := by
  let s := (univ : Finset (Fin 6)).erase i
  have c : s.card = 5 := by simp [s, card_erase_of_mem]
  have e := prod_dvd_prod_of_dvd (s:=s) (fun _ => q) d
    (fun j hj => h j (mem_erase.mp hj).1)
  rw [prod_const, c] at e
  exact dvd_trans e (prod_dvd_prod_of_subset _ _ d (subset_univ _))

theorem m_four (h : ∀ j, j ≠ i → q ∣ d j) (l : Fin 6) : q^4 ∣ five d l := by
  let s := (univ : Finset (Fin 6)).erase l
  have c : s.card = 5 := by simp [s, card_erase_of_mem]
  have ce : 4 ≤ (s.erase i).card := by
    by_cases hi : i ∈ s
    · have t := card_erase_add_one hi
      omega
    · rw [erase_eq_of_notMem hi, c]
      decide
  have e := prod_dvd_prod_of_dvd (s:=s.erase i) (fun _ => q) d
    (fun j hj => h j (mem_erase.mp hj).1)
  rw [prod_const] at e
  exact dvd_trans (pow_dvd_pow q ce) (dvd_trans e
    (prod_dvd_prod_of_subset _ _ d (erase_subset i s)))

theorem multiplicities (h : ∀ j, j ≠ i → q ∣ d j)
    (hx : expands P x (a • five d)) :
    q^5 ∣ ∏ j, d j ∧ ∀ k, q^4 ∣ x k ^ 2 := by
  refine ⟨m_five h, ?_⟩
  intro k
  rw [pow_two, hx k k]
  apply dvd_sum
  intro l _
  rw [Pi.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (m_four h l) a) _

theorem square_drop {b t : ℤ} (h : b^4 ∣ t^2) : b^2 ∣ t := by
  rw [← Int.pow_dvd_pow_iff (n:=2) (by decide), ← pow_mul]
  exact h

private theorem unit_product {s : Finset (Fin 6)} (h : ∀ j ∈ s, IsUnit (d j)) :
    IsUnit (∏ j ∈ s, d j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s hl ih =>
    rw [prod_insert hl]
    exact (h l (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem one_factor (hx : expands P x (a • five d)) (ha : IsUnit a)
    (hi : d i = 0) (h : ∀ j, j ≠ i → IsUnit (d j))
    (k : Fin 3) (hk : IsUnit (P k i)) :
    ∃ c, IsUnit c ∧ ∀ j, x j = c * P j i := by
  have hu : IsUnit (a * five d i) :=
    ha.mul (unit_product (fun j hj => h j (mem_erase.mp hj).1))
  have key (j : Fin 3) : x k * x j = (a * five d i) * (P k i * P j i) := by
    rw [hx k j, sum_eq_single_of_mem i (mem_univ _)]
    · rfl
    · intro l hl hli
      have ez : five d l = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨Ne.symm hli, mem_univ _⟩) hi
      simp [ez]
  have u : IsUnit (x k * x k) := (key k).symm ▸ hu.mul (hk.mul hk)
  obtain ⟨r,hr⟩ := u.exists_right_inv
  have u' : IsUnit (x k) := IsUnit.of_mul_eq_one (x k * r) (by rw [← mul_assoc,hr])
  obtain ⟨s,hs⟩ := u'.exists_right_inv
  have us : IsUnit s := IsUnit.of_mul_eq_one (x k) (by rw [mul_comm,hs])
  refine ⟨s*(a*five d i)*P k i, (us.mul hu).mul hk, ?_⟩
  intro j
  apply u'.mul_left_cancel
  rw [key j, ← mul_assoc (x k), ← mul_assoc (x k), ← mul_assoc (x k), hs, one_mul]
  simp only [mul_assoc]

#print axioms multiplicities
#print axioms square_drop
#print axioms one_factor
end ThreeCubesResearch.FX.Gale

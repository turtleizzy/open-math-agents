import Mathlib

/-! Content in the two opposite scalings, including a determinant bound using two distinct columns. -/
namespace ThreeCubesResearch.IX.Polar

variable {R : Type*} [CommRing R]

/-- A pair of lower bounds for the powers dividing a homogeneous form
after each of the two variables has been scaled separately. -/
structure Weighted (p : R) (h a b n : ℕ) (f : ℕ → R) : Prop where
  up : ∀ i ≤ n, p^a ∣ p^(i*h)*f i
  down : ∀ i ≤ n, p^b ∣ p^((n-i)*h)*f i

variable {p : R} {h a b c d m n : ℕ} {f g : ℕ → R}

theorem Weighted.extremes (w : Weighted p h a b n f) : p^a ∣ f 0 ∧ p^b ∣ f n := by
  constructor
  · simpa using w.up 0 (Nat.zero_le n)
  · simpa using w.down n le_rfl

theorem small_of_unit [IsDomain R] (hp : p ≠ 0) {x : R}
    (hx : ¬ p ∣ x) (hw : p^a ∣ p^b*x) : a ≤ b := by
  by_contra! u
  have h1 : p^(b+1) ∣ p^b*x := dvd_trans (pow_dvd_pow _ u) hw
  rw [pow_succ] at h1
  exact hx ((mul_dvd_mul_iff_left (pow_ne_zero b hp)).mp h1)

theorem Weighted.primitive [IsDomain R] (w : Weighted p h a b n f)
    (hp : p ≠ 0) (unit : ∃ i ≤ n, ¬ p ∣ f i) (r : ℕ) :
    a ≤ (r-1)*h ∨ b ≤ (n-r)*h := by
  obtain ⟨i,hi,hu⟩ := unit
  rcases lt_or_ge i r with l|l
  · exact Or.inl ((small_of_unit hp hu (w.up i hi)).trans
      (Nat.mul_le_mul_right h (by omega)))
  · exact Or.inr ((small_of_unit hp hu (w.down i hi)).trans
      (Nat.mul_le_mul_right h (by omega)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}

/-- The determinant is divisible by the product even for columns
whose common divisors are powers of the same prime. -/
theorem columns (M : Matrix ι ι R) (hij : i ≠ j) {s t : R}
    (hi : ∀ k, s ∣ M k i) (hj : ∀ k, t ∣ M k j) : s*t ∣ M.det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have h1 : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have h2 : j ∈ (Finset.univ.erase i : Finset ι) :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ (fun r ↦ M (σ r) r) h1,
      ← Finset.mul_prod_erase _ (fun r ↦ M (σ r) r) h2]
  exact mul_dvd_mul (hi _) (dvd_mul_of_dvd_left (hj _) _)

/-- The two endpoint columns of a Sylvester matrix. -/
theorem endpoints (M : Matrix ι ι R) (hij : i ≠ j)
    (wf : Weighted p h a b m f) (wg : Weighted p h c d n g)
    (hi : ∀ k, M k i = 0 ∨ M k i = f 0 ∨ M k i = g 0)
    (hj : ∀ k, M k j = 0 ∨ M k j = f m ∨ M k j = g n) :
    p^(min a c + min b d) ∣ M.det := by
  rw [pow_add]
  apply columns M hij
  · intro k
    rcases hi k with e|e|e <;> rw [e]
    · exact dvd_zero _
    · exact dvd_trans (pow_dvd_pow _ (min_le_left _ _)) wf.extremes.1
    · exact dvd_trans (pow_dvd_pow _ (min_le_right _ _)) wg.extremes.1
  · intro k
    rcases hj k with e|e|e <;> rw [e]
    · exact dvd_zero _
    · exact dvd_trans (pow_dvd_pow _ (min_le_left _ _)) wf.extremes.2
    · exact dvd_trans (pow_dvd_pow _ (min_le_right _ _)) wg.extremes.2

#print axioms Weighted.extremes
#print axioms small_of_unit
#print axioms Weighted.primitive
#print axioms columns
#print axioms endpoints

end ThreeCubesResearch.IX.Polar

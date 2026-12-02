import SquarefreeCubicGrid
import PrimeDenominatorForms
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Factorial

/-! # Local parameter classes and the height bound for a binary cubic square divisor -/
namespace ThreeCubesResearch.SquarefreeCubicParameters

open Finset Polynomial PrimeDenominatorForms SquarefreeCubicGrid

theorem integer_value_ne_zero {a b c d : ℤ} (ha : a ≠ 0)
    (irr : Irreducible (polynomial a b c d)) (u v : ℤ) (hv : v ≠ 0) :
    form a b c d u v ≠ 0 := by
  intro e
  have va : (v : ℚ) ≠ 0 := by exact_mod_cast hv
  have he : (a : ℚ) * u ^ 3 + b * u ^ 2 * v + c * u * v ^ 2 + d * v ^ 3 = 0 := by
    exact_mod_cast e
  have hr : (polynomial a b c d).IsRoot ((u : ℚ) / v) := by
    simp only [Polynomial.IsRoot, polynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp
    linear_combination he
  have deg := Polynomial.degree_eq_one_of_irreducible_of_root irr hr
  have hqa : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have h3 : (polynomial a b c d).natDegree = 3 := by unfold polynomial; compute_degree!
  have h1 : (polynomial a b c d).natDegree = 1 := natDegree_eq_of_degree_eq_some deg
  omega

theorem value_ne_zero {a b c d : ℤ} (ha : a ≠ 0)
    (irr : Irreducible (polynomial a b c d)) (u v : ℕ) (hv : 0 < v) :
    form a b c d u v ≠ 0 :=
  integer_value_ne_zero ha irr u v (by exact_mod_cast hv.ne')

theorem value_natAbs_le (a b c d : ℤ) {u v Z : ℕ} (hu : u ≤ Z) (hv : v ≤ Z) :
    (form a b c d u v).natAbs ≤ (a.natAbs + b.natAbs + c.natAbs + d.natAbs) * Z ^ 3 := by
  unfold form
  calc
    _ ≤ (((a * (u : ℤ) ^ 3).natAbs + (b * (u : ℤ) ^ 2 * v).natAbs) +
         (c * u * (v : ℤ) ^ 2).natAbs) + (d * (v : ℤ) ^ 3).natAbs := by
      apply (Int.natAbs_add_le _ _).trans
      apply Nat.add_le_add_right
      apply (Int.natAbs_add_le _ _).trans
      apply Nat.add_le_add_right
      exact Int.natAbs_add_le _ _
    _ ≤ a.natAbs * Z ^ 3 + b.natAbs * Z ^ 2 * Z +
        c.natAbs * Z * Z ^ 2 + d.natAbs * Z ^ 3 := by
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      gcongr
    _ = _ := by ring

theorem common_dvd {p u v : ℕ} (pu : p ∣ u) (pv : p ∣ v) (a b c d : ℤ) :
    (p : ℤ) ∣ form a b c d u v := by
  obtain ⟨u', rfl⟩ := pu
  obtain ⟨v', hv⟩ := pv
  rw [hv]
  use (p : ℤ) ^ 2 * form a b c d u' v'
  simp [form]
  ring

/-- Choose an endpoint at each small prime where its coefficient is a unit. -/
theorem endpoint_grid (a b c d : ℤ) (hcop : IsCoprime a d) (K : ℕ) :
    ∃ A B : ℕ, A < K.factorial ∧ B < K.factorial ∧
      ∀ (p : ℕ), p.Prime → p ≤ K → ∀ Y i j : ℕ,
        ¬(p : ℤ) ∣ form a b c d (coord K.factorial A Y i) (coord K.factorial B Y j) := by
  classical
  let S := (range (K + 1)).filter Nat.Prime
  have prime (p : ℕ) (hp : p ∈ S) := (mem_filter.mp hp).2
  have nz : ∀ p ∈ S, id p ≠ 0 := fun p hp => (prime p hp).ne_zero
  have pp : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq e
    exact (Nat.coprime_primes (prime p hp) (prime q hq)).mpr e
  let residue (f : ℕ → ℕ) := (Nat.chineseRemainderOfFinset f id S nz pp).val % K.factorial
  let f (p : ℕ) : ℕ := if (p : ℤ) ∣ a then 0 else 1
  let g (p : ℕ) : ℕ := if (p : ℤ) ∣ a then 1 else 0
  have val (w : ℕ → ℕ) (p : ℕ) (hp : p.Prime) (hkp : p ≤ K) (Y i : ℕ) :
      (coord K.factorial (residue w) Y i : ZMod p) = w p := by
    have hd := hp.dvd_factorial.mpr hkp
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
    have hm := (Nat.mod_modEq (Nat.chineseRemainderOfFinset w id S nz pp).val K.factorial).of_dvd hd
    have mem : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have cl := (Nat.chineseRemainderOfFinset w id S nz pp).property p mem
    simp only [coord, Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (hm.trans cl)
  refine ⟨residue f, residue g, Nat.mod_lt _ (Nat.factorial_pos _), Nat.mod_lt _ (Nat.factorial_pos _), ?_⟩
  intro p hp hk Y i j hd
  let : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
  simp only [form, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    val f p hp hk Y i, val g p hp hk Y j] at he
  by_cases hpa : (p : ℤ) ∣ a
  · have hz : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hpa
    have dz : (d : ZMod p) = 0 := by simpa [f, g, hpa] using he
    obtain ⟨x, y, be⟩ := hcop
    have imp := congrArg (Int.castRingHom (ZMod p)) be
    simp [hz, dz] at imp
  · exact hpa ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa [f, g, hpa] using he))

#print axioms value_ne_zero
#print axioms value_natAbs_le
#print axioms endpoint_grid

end ThreeCubesResearch.SquarefreeCubicParameters

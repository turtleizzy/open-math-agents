module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field

/-! A finite grid certifies geometric absence of common roots of any
family of integer polynomials. -/
namespace ThreeCubesResearch.IntegerFiberGrid
open Polynomial
open scoped nonZeroDivisors

/-- An integer polynomial whose values are small on a sufficiently spaced
grid, and constant modulo that spacing, is constant if there are more nodes
than its degree. -/
public theorem degree_zero_of_grid {α ι : Type*} [Fintype α] [Nonempty α]
    (F : ι → ℤ[X]) (G : ℤ[X]) (hdiv : ∀ i, G ∣ F i)
    (t : α → ℤ) (hinj : Function.Injective t) {B L : ℤ}
    (hL : 2*B<L) (hgrid : ∀ s u, t s≡t u [ZMOD L])
    (hsmall : ∀ s, ∀ d : ℤ, (∀ i, d ∣ (F i).eval (t s)) → |d|≤B)
    (hdegree : G.natDegree < Fintype.card α) : G.natDegree=0 := by
  classical
  let s₀ : α := Classical.arbitrary α
  have hs (s : α) : |G.eval (t s)|≤B :=
    hsmall s _ (fun i => map_dvd (evalRingHom (t s)) (hdiv i))
  have he (s : α) : G.eval (t s)=G.eval (t s₀) := by
    have d := (hgrid s s₀).dvd.trans (sub_dvd_eval_sub (t s₀) (t s) G)
    by_contra h
    have hn : G.eval (t s₀)-G.eval (t s)≠0 := sub_ne_zero.mpr (Ne.symm h)
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr d)
    have ha := abs_le.1 (hs s)
    have hb := abs_le.1 (hs s₀)
    omega
  have z : G-C (G.eval (t s₀))=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro i; simp only [eval_sub,eval_C,he i,sub_self]
    · exact (natDegree_sub_le _ _).trans_lt (by simpa using hdegree)
  rw [sub_eq_zero.mp z,natDegree_C]

/-- A common root in any characteristic-zero field produces a nonconstant
common integral divisor by clearing denominators in its rational minimal
polynomial and applying Gauss's lemma. -/
public theorem no_common_root {K ι : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (F : ι → ℤ[X]) (hn : ∃ i, F i≠0)
    (h : ∀ G : ℤ[X], (∀ i, G∣F i) → G.natDegree=0) (x : K) :
    ∃ i, aeval x (F i)≠0 := by
  classical
  by_contra! z
  obtain ⟨i,hi⟩ := hn
  have zz (j : ι) : aeval x ((F j).map (algebraMap ℤ ℚ))=0 := by
    rw [aeval_map_algebraMap,z]
  have integral : IsIntegral ℚ x := IsAlgebraic.isIntegral
    ⟨_,fun eq => hi ((Polynomial.map_eq_zero_iff (Int.cast_injective (α:=ℚ))).1 eq),zz i⟩
  let M := minpoly ℚ x
  let G := IsLocalization.integerNormalization ℤ⁰ M
  have Gne : G≠0 := fun hG => minpoly.ne_zero integral
    ((IsFractionRing.integerNormalization_eq_zero_iff (A:=ℤ)).1 hG)
  obtain ⟨b,hb,hmap⟩ := IsLocalization.integerNormalization_spec ℤ⁰ M
  have hb' : (b:ℚ)≠0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have dv : G.map (algebraMap ℤ ℚ)∣M := by
    change (IsLocalization.integerNormalization ℤ⁰ M).map _∣M
    rw [hmap]
    rw [← IsScalarTower.algebraMap_smul ℚ b M,smul_eq_C_mul]
    refine ⟨C (b:ℚ)⁻¹,?_⟩
    rw [mul_right_comm,←map_mul]
    simp [hb']
  have all (j : ι) : G.primPart∣F j :=
    G.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map
      ((map_dvd (mapRingHom (algebraMap ℤ ℚ)) G.primPart_dvd).trans
        (dv.trans (minpoly.dvd ℚ x (zz j))))
  have hd := h _ all
  rw [natDegree_primPart] at hd
  have root : aeval x G=0 :=
    IsLocalization.integerNormalization_aeval_eq_zero ℤ⁰ M (minpoly.aeval ℚ x)
  rw [eq_C_of_natDegree_eq_zero hd,aeval_C] at root
  exact Gne (by rw [eq_C_of_natDegree_eq_zero hd,show G.coeff 0=0 by exact Int.cast_injective (α:=K) (root.trans (Int.cast_zero).symm),map_zero])

#print axioms no_common_root
end ThreeCubesResearch.IntegerFiberGrid

import PolynomialSectionScalars
import Mathlib.Algebra.Polynomial.Roots

/-! A quantitative divisor bound on the squarefree targets of a rational
section, with a uniform bound on the degree of its denominator polynomial. -/
namespace ThreeCubesResearch.SectionDivisorCount
open Polynomial Finset

theorem enumerate_if (good : ℤ → Prop) (nez : ∀ n, good n → n≠0) (L : ℤ) (hn : L≠0) (Q : ℤ → ℤ[X]) (d : ℕ) (D : Finset ℤ)
    (bound : ∀ n h a b : ℤ, good n → L*n=h^3*a*b^2*((Q b).eval a)^3 →
      b∈D ∧ h∈D ∧ (Q b).eval a∈D)
    (deg : ∀ b : ℤ, b≠0 → 0<(Q b).degree ∧ (Q b).natDegree≤d) :
    ∃ F : Finset ℤ, F.card≤D.card^3*d ∧ ∀ n h a b : ℤ, good n →
      L*n=h^3*a*b^2*((Q b).eval a)^3 → n∈F := by
  classical
  let roots (b q : ℤ) := if b=0 then ∅ else ((Q b-C q).roots).toFinset
  have small (b q : ℤ) : (roots b q).card≤d := by
    by_cases zero : b=0
    · simp [roots,zero]
    · exact (by simpa [roots,zero] using
        ((Q b-C q).roots.toFinset_card_le.trans
          ((card_roots_sub_C' (a:=q) (deg b zero).1).trans (deg b zero).2)))
  let val (b q h a : ℤ) := h^3*a*b^2*q^3/L
  let inner (b q : ℤ) := D.biUnion fun h => (roots b q).image (val b q h)
  let middle (b : ℤ) := D.biUnion (inner b)
  have ic (b q : ℤ) : (inner b q).card≤D.card*d := by
    apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_sum (s:=D) (g:=fun _ => d) (fun h _ =>
      (Finset.card_image_le (f:=val b q h)).trans (small b q))
  have mc (b : ℤ) : (middle b).card≤D.card*(D.card*d) := by
    apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_sum (s:=D) (g:=fun _ => D.card*d) (fun q _ => ic b q)
  refine ⟨D.biUnion middle,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ b ∈ D,D.card*(D.card*d) := Finset.sum_le_sum (fun b _ => mc b)
      _ = _ := by simp; ring
  · intro n h a b sf eq
    by_cases nn : n=0
    · exact False.elim ((nez n sf) nn)
    obtain ⟨bb,hh,qq⟩ := bound n h a b sf eq
    have nz : b≠0 := by rintro rfl; simp [hn,nn] at eq
    let q := (Q b).eval a
    have ha : a∈roots b q := by
      simp only [roots,if_neg nz,Multiset.mem_toFinset]
      exact (mem_roots_sub_C (deg b nz).1).mpr rfl
    apply Finset.mem_biUnion.mpr
    refine ⟨b,bb,Finset.mem_biUnion.mpr ⟨q,qq,Finset.mem_biUnion.mpr
      ⟨h,hh,Finset.mem_image.mpr ⟨a,ha,?_⟩⟩⟩⟩
    dsimp [val,q]
    rw [←eq,mul_comm]
    exact Int.mul_ediv_cancel n hn

theorem enumerate (L : ℤ) (hn : L≠0) (Q : ℤ → ℤ[X]) (d : ℕ) (D : Finset ℤ)
    (inc : ∀ w : ℤ, w∣L → w∈D)
    (deg : ∀ b : ℤ, b≠0 → 0<(Q b).degree ∧ (Q b).natDegree≤d) :
    ∃ F : Finset ℤ, F.card≤D.card^3*d ∧ ∀ n h a b : ℤ, Squarefree n →
      L*n=h^3*a*b^2*((Q b).eval a)^3 → n∈F := by
  apply enumerate_if Squarefree (fun _ h => h.ne_zero) L hn Q d D _ deg
  intro n h a b sf eq
  obtain ⟨bb,hh,qq⟩ := RescaledSectionTargets.divisors_multiplier sf eq
  exact ⟨inc _ bb,inc _ hh,inc _ qq⟩

/-- If the homogeneous denominator has the factor b, the same finite divisor
enumeration works on cubefree inputs. -/
theorem cubefree_pole (L : ℤ) (hn : L≠0) (Q : ℤ → ℤ[X]) (d : ℕ) (D : Finset ℤ)
    (inc : ∀ w : ℤ, w∣L → w∈D)
    (vertical : ∀ a b : ℤ, b∣(Q b).eval a)
    (deg : ∀ b : ℤ, b≠0 → 0<(Q b).degree ∧ (Q b).natDegree≤d) :
    ∃ F : Finset ℤ, F.card≤D.card^3*d ∧ ∀ n h a b : ℤ, PolynomialSectionScalars.Cubefree n →
      L^3*n=h^3*a*b^2*((Q b).eval a)^3 → n∈F := by
  apply enumerate_if PolynomialSectionScalars.Cubefree _ (L^3) (pow_ne_zero _ hn) Q d D _ deg
  · intro n sf nn
    subst n
    have h := sf 0 (dvd_zero _)
    simp at h
  · intro n h a b sf eq
    let q := (Q b).eval a
    have dv : h*q∣L := PolynomialSectionScalars.absorb hn sf
      ⟨a*b^2, by rw [eq]; dsimp [q]; ring⟩
    have qq : q∣L := (dvd_mul_left q h).trans dv
    exact ⟨inc _ ((vertical a b).trans qq),inc _ ((dvd_mul_right h q).trans dv),inc _ qq⟩

#print axioms enumerate_if
#print axioms cubefree_pole
#print axioms enumerate
end ThreeCubesResearch.SectionDivisorCount

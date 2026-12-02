import SectionDivisorCount
import ReducedSectionCertificate

/-! Finite exact search on a fixed-level rational curve having a rational
pole at infinity and at least one additional finite pole. -/
namespace ThreeCubesResearch.FixedLevelPoleTest
open Polynomial Finset

theorem divisor_condition (L W : ℤ) (P x U : Fin 3 → ℤ)
    (eq : ∀ i,P i=W*x i) (cert : ∑ i,U i*P i=L) : W∣L :=
  ⟨∑ i,U i*x i,by rw [←cert]; simp only [Fin.sum_univ_three,eq]; ring⟩

theorem enumerate (L : ℤ) (E : Finset ℤ) (inc : ∀ v : ℤ,v∣L → v∈E)
    (Q : ℤ → ℤ[X]) (d : ℕ) (deg : ∀ b : ℤ,b≠0 → 0<(Q b).degree ∧ (Q b).natDegree≤d)
    (P : ℤ → ℤ → Fin 3 → ℤ)
    (cert : ∀ a b, IsCoprime a b → ∃ U : Fin 3 → ℤ, ∑ i,U i*P a b i=L)
    (k : ℕ) :
    ∃ F : Finset (ℤ × ℤ), F.card≤E.card^2*d ∧ ∀ a b : ℤ, b≠0 → IsCoprime a b →
      (∃ v : Fin 3 → ℤ, ∀ i,P a b i=b^(k+1)*(Q b).eval a*v i) → (a,b)∈F := by
  classical
  let fibers (b q : ℤ) := if b=0 then (∅ : Finset ℤ) else ((Q b-C q).roots).toFinset
  have small (b q : ℤ) : (fibers b q).card≤d := by
    by_cases zero : b=0
    · simp [fibers,zero]
    · simp only [fibers,if_neg zero]
      exact (Q b-C q).roots.toFinset_card_le.trans
        ((card_roots_sub_C' (a:=q) (deg b zero).1).trans (deg b zero).2)
  let pairs (b : ℤ) := E.biUnion fun q => (fibers b q).image (fun a => (a,b))
  have sc (b : ℤ) : (pairs b).card≤E.card*d := by
    apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_sum (s:=E) (g:=fun _ => d)
      (fun q _ => (Finset.card_image_le (f:=fun a : ℤ => (a,b))).trans (small b q))
  refine ⟨E.biUnion pairs,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ b ∈ E,E.card*d := Finset.sum_le_sum (fun b _ => sc b)
      _ = _ := by simp; ring
  · rintro a b nz cop ⟨v,ev⟩
    obtain ⟨U,eu⟩ := cert a b cop
    let q := (Q b).eval a
    have w : b^(k+1)*q∣L := divisor_condition L _ (P a b) v U ev eu
    have bb : b∈E := inc _ ((show b∣b^(k+1)*q from ⟨b^k*q,by ring⟩).trans w)
    have qq : q∈E := inc _ ((dvd_mul_left q _).trans w)
    have root : a∈fibers b q := by
      simp only [fibers,if_neg nz,Multiset.mem_toFinset]
      exact (mem_roots_sub_C (deg b nz).1).mpr rfl
    exact Finset.mem_biUnion.mpr ⟨b,bb,Finset.mem_biUnion.mpr ⟨q,qq,Finset.mem_image.mpr ⟨a,root,rfl⟩⟩⟩

#print axioms divisor_condition
#print axioms enumerate
end ThreeCubesResearch.FixedLevelPoleTest

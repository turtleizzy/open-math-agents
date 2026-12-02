import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed

/-! Finite Euler-product majorant for integral ideals of bounded norm. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open NumberField Finset UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]
abbrev Id := Ideal (𝓞 K)

def ideals (Y : ℕ) : Finset (Id K) := by
  classical
  exact ((Ideal.finite_setOfPred_absNorm_le (S:=𝓞 K) Y).toFinset).erase 0

@[simp] theorem mem_ideals (Y : ℕ) (I : Id K) :
    I ∈ ideals K Y ↔ I≠0 ∧ Ideal.absNorm I≤Y := by
  classical
  simp [ideals]

def primes (Y : ℕ) : Finset (Id K) := by
  classical
  exact (ideals K Y).filter Prime

def normInv (I : Id K) : ℝ := (Ideal.absNorm I : ℝ)⁻¹

theorem norm_ge_two {P : Id K} (hp : Prime P) : 2≤Ideal.absNorm P := by
  have h0 : Ideal.absNorm P≠0 := by simpa [Ideal.absNorm_eq_zero_iff] using hp.ne_zero
  have h1 : Ideal.absNorm P≠1 := fun e => hp.not_isUnit ((Ideal.isUnit_iff).mpr (Ideal.absNorm_eq_one_iff.mp e))
  omega

theorem finite_euler (Y : ℕ) :
    ∑ I ∈ ideals K Y, normInv K I ≤
      ∏ P ∈ primes K Y, (1 - normInv K P)⁻¹ := by
  classical
  let S := ideals K Y
  let T := primes K Y
  let m := ∑ I ∈ S, (factors I).card
  let V := (p : T) → Fin (m+1)
  let make (v : V) : Id K := ∏ p:T, p.1^(v p).val
  have sub : S ⊆ (univ : Finset V).image make := by
    intro I hI
    have memI := (mem_ideals K Y I).mp hI
    have hfac : (factors I).toFinset⊆T := by
      intro P hP
      replace hP := Multiset.mem_toFinset.mp hP
      have hp := prime_of_factor P hP
      have hd := map_dvd Ideal.absNorm (dvd_of_mem_factors hP)
      have positive := Nat.pos_of_ne_zero (show Ideal.absNorm I≠0 by
        exact fun e => memI.1 (Ideal.absNorm_eq_zero_iff.mp e))
      exact mem_filter.mpr ⟨(mem_ideals ..).mpr ⟨hp.ne_zero,(Nat.le_of_dvd positive hd).trans memI.2⟩,hp⟩
    have le (P : Id K) : (factors I).count P≤m :=
      (Multiset.count_le_card _ _).trans (single_le_sum (f:=fun I => (factors I).card) (fun _ _ => Nat.zero_le _) hI)
    let v : V := fun p => ⟨(factors I).count p.1, Nat.lt_succ_of_le (le _)⟩
    refine mem_image.mpr ⟨v,mem_univ _,?_⟩
    change (∏ p : T, (p.1 : Id K)^(factors I).count p.1)=I
    calc
      _ = ∏ P ∈ T, P^(factors I).count P := T.prod_coe_sort _
      _ = ∏ P ∈ (factors I).toFinset, P^(factors I).count P := (prod_subset hfac (by
        intro P _ hp
        rw [Multiset.count_eq_zero.mpr (fun h => hp (Multiset.mem_toFinset.mpr h)),pow_zero])).symm
      _ = (factors I).prod := by simpa using (prod_multiset_map_count (factors I) id).symm
      _ = I := associated_iff_eq.mp (factors_prod memI.1)
  have norm (v : V) : normInv K (make v) = ∏ p:T, (normInv K p.1)^(v p).val := by
    simp [normInv,make,map_prod]
  calc
    _ ≤ ∑ I ∈ (univ : Finset V).image make, normInv K I :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold normInv; positivity)
    _ ≤ ∑ v : V, normInv K (make v) :=
      sum_image_le_of_nonneg (fun _ _ => by unfold normInv; positivity)
    _ = ∏ p : T, ∑ k : Fin (m+1), (normInv K p.1)^k.val := by simp_rw [norm]; rw [Fintype.prod_sum]
    _ ≤ ∏ p : T, (1 - normInv K p.1)⁻¹ := by
      apply prod_le_prod
      · intro p _
        apply sum_nonneg
        intro _ _
        unfold normInv
        positivity
      · intro p _
        have hp := (mem_filter.mp p.property).2
        have h2 := norm_ge_two K hp
        have pos : 0≤normInv K p.1 := by unfold normInv; positivity
        have lt : normInv K p.1<1 := by
          unfold normInv
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<Ideal.absNorm p.1 by omega))
        have sum := hasSum_geometric_of_lt_one pos lt
        rw [Fin.sum_univ_eq_sum_range]
        exact sum.summable.sum_le_tsum _ (fun _ _ => pow_nonneg pos _) |>.trans_eq sum.tsum_eq
    _ = _ := T.prod_coe_sort (fun P => (1-normInv K P)⁻¹)

#print axioms finite_euler
end ThreeCubesResearch.DegreeOnePrimeEuler

import HBMTranslatedHeckeSmoothIdeals

/-! Rectangular truncations in the prime-ideal exponents eventually
contain any given finite collection of nonzero integral ideals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSmoothExhaust
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeSmoothIdeals HBMTranslatedHeckeEuler
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem exists_factors (I : NZ K) :
    ∃ F : Multiset (PrimeIdeals K),(F.map Subtype.val).prod=I := by
  obtain ⟨F,prime,eq⟩ := UniqueFactorizationMonoid.exists_prime_factors I.val (nonZeroDivisors.coe_ne_zero I)
  let lift (i : {x // x∈F}) : PrimeIdeals K :=
    ⟨⟨i.val,mem_nonZeroDivisors_iff_ne_zero.2 (prime _ i.property).ne_zero⟩,
      (Ideal.isPrime_of_prime (prime _ i.property)).isMaximal (prime _ i.property).ne_zero⟩
  refine ⟨F.attach.map lift,Subtype.ext ?_⟩
  change (Submonoid.subtype (NZ K)) (((F.attach.map lift).map Subtype.val).prod)=I.val
  rw [map_multiset_prod,Multiset.map_map,Multiset.map_map]
  simpa only [show (Submonoid.subtype (NZ K)) ∘ Subtype.val ∘ lift=Subtype.val from rfl,
    Function.comp_assoc,Multiset.attach_map_val] using (associated_iff_eq.1 eq)

def factors (I : NZ K) : Multiset (PrimeIdeals K) := (exists_factors I).choose

def box (S : Finset (PrimeIdeals K)) (m : ℕ) : Finset (NZ K) :=
  (Fintype.piFinset (fun _ : S => range m)).image (smooth Subtype.val)

theorem in_box {S : Finset (PrimeIdeals K)} {m : ℕ} (I : NZ K)
    (hS : (factors I).toFinset⊆S) (hm : (factors I).card < m) : I∈box S m := by
  let F := factors I
  let e (P : S) := F.count P.val
  refine mem_image.2 ⟨e,?_,?_⟩
  · apply Fintype.mem_piFinset.2
    intro p;exact mem_range.2 <| (Multiset.count_le_card _ _).trans_lt hm
  · have f : (F.map Subtype.val).prod=I := (exists_factors I).choose_spec
    rw [←f,prod_multiset_map_count,show smooth Subtype.val e=∏ p∈S,p.val^(F.count p) by
      rw [smooth,univ_eq_attach,←prod_attach S (fun p : PrimeIdeals K => p.val^(F.count p))]]
    symm;apply prod_subset hS
    intro p _ hp
    rw [Multiset.mem_toFinset] at hp
    rw [Multiset.count_eq_zero.2 hp,pow_zero]

theorem cofinal (W : Finset (NZ K)) :
    ∃ P : Finset (PrimeIdeals K),∃ n : ℕ,∀ S (_ : P⊆S) m (_ : n ≤ m),W⊆box S m := by
  refine ⟨W.biUnion (fun I => (factors I).toFinset),W.sup (fun I => (factors I).card)+1,?_⟩
  intro S hS m hm I hi
  apply in_box I
  · exact (subset_biUnion_of_mem _ hi).trans hS
  · have h := le_sup (f:=fun J : NZ K => (factors J).card) hi
    omega

#print axioms exists_factors
#print axioms cofinal
end ThreeCubesResearch.HBMTranslatedHeckeSmoothExhaust

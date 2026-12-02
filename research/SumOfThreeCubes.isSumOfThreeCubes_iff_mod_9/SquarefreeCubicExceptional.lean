import SimultaneousSquarefreeCubics

/-! # Unconditional simultaneous squarefree sieve outside a fixed modulus

For k irreducible cubics, every prime greater than 3k and prime to every
leading coefficient admits a common unit input with second coordinate one.
-/
namespace ThreeCubesResearch.SquarefreeCubicExceptional

open Finset Polynomial PrimeDenominatorForms SquarefreeCubicLocalRoots

theorem common_unit {k p : ℕ} (hp : p.Prime) (large : 3*k < p) (a b c d : Fin k → ℤ)
    (unit : ∀ i, ¬(p : ℤ) ∣ a i) :
    ∃ u v : ℕ, ∀ i, ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) u v := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F (i : Fin k) : (ZMod p)[X] := C (a i : ZMod p)*X^3+C (b i : ZMod p)*X^2+
    C (c i : ZMod p)*X+C (d i : ZMod p)
  have top (i : Fin k) : (a i : ZMod p) ≠ 0 := fun eq =>
    unit i ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eq)
  have deg (i : Fin k) : (F i).natDegree = 3 := by
    have := top i; dsimp [F]; compute_degree!
  let S (i : Fin k) := (F i).roots.toFinset
  have bound (i : Fin k) : (S i).card ≤ 3 := (Multiset.toFinset_card_le _).trans
    ((card_roots' (F i)).trans_eq (deg i))
  have ct : (univ.biUnion S).card ≤ 3*k := calc
    _ ≤ (univ : Finset (Fin k)).card*3 := card_biUnion_le_card_mul _ _ _ (fun i _ => bound i)
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨r,_,out⟩ : ∃ r ∈ (univ : Finset (ZMod p)), r ∉ univ.biUnion S := by
    apply not_subset.mp
    intro sub
    have le := (card_le_card sub).trans ct
    rw [Finset.card_univ,ZMod.card] at le
    omega
  refine ⟨r.val,1,fun i dv => out (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)⟩
  apply Multiset.mem_toFinset.mpr
  have nz : F i ≠ 0 := by intro e; have := deg i; simp [e] at this
  apply (mem_roots nz).mpr
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
  simpa [IsRoot,F,form,ZMod.natCast_zmod_val] using eq

/-- One explicit positive integer contains all possible joint unit obstructions. -/
def exceptional {k : ℕ} (a : Fin k → ℤ) : ℕ := (3*k).factorial * ∏ i, (a i).natAbs

theorem exceptional_pos {k : ℕ} {a : Fin k → ℤ} (lead : ∀ i, a i ≠ 0) : 0 < exceptional a :=
  Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun i _ => Int.natAbs_pos.mpr (lead i))

theorem simultaneous {k : ℕ} (hk : 0 < k) (a b c d : Fin k → ℤ)
    (lead : ∀ i, a i ≠ 0) (irr : ∀ i, Irreducible (polynomial (a i) (b i) (c i) (d i)))
    {N : ℕ} (hN : 0 < N) (ex : exceptional a ∣ N) (U V : ℕ)
    (primitive : ∀ p : ℕ, p.Prime → p ∣ N → ¬(p ∣ U ∧ p ∣ V)) (L : ℕ) :
    ∃ u v : ℕ, L<u ∧ L<v ∧ u<2*v ∧ v<2*u ∧ u ≡ U [MOD N] ∧ v ≡ V [MOD N] ∧
      u.Coprime v ∧ ∀ i, form (a i) (b i) (c i) (d i) u v ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬p ∣ N → ¬p^2 ∣ (form (a i) (b i) (c i) (d i) u v).natAbs) ∧
        ∀ p : ℕ, p.Prime → ¬p ∣ N → p≤L → ¬(p : ℤ) ∣ form (a i) (b i) (c i) (d i) u v := by
  apply SimultaneousSquarefreeCubics.outside_modulus hk a b c d lead irr hN U V primitive _ L
  intro p hp pn
  refine common_unit hp ?_ a b c d ?_
  · by_contra! le
    exact pn (((hp.dvd_factorial.mpr le).trans (dvd_mul_right _ _)).trans ex)
  · intro i dv
    have dd := Int.natCast_dvd.mp dv
    have dw := Finset.dvd_prod_of_mem (fun j => (a j).natAbs) (mem_univ i)
    exact pn (((dd.trans dw).trans (dvd_mul_left _ _)).trans ex)

#print axioms common_unit
#print axioms simultaneous
end ThreeCubesResearch.SquarefreeCubicExceptional

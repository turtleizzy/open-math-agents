import Dec30QCRayUnit

/-! Hensel lifting and CRT with a specified local embedding at each prime. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

namespace Branch
variable {n c : ℤ} {p : ℕ} {b : Branch n c}

def permits (b : Branch n c) (p : ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ i, (p:ℤ)^i ∣ a i^3-c ∧ (b.W (a i):ZMod p) ≠ 0) ∧
    ∀ i j, i ≤ j → a i ≡ a j [ZMOD (p:ℤ)^i]

theorem W_keep {t u : ℤ} (e : t ≡ u [ZMOD (p:ℤ)]) (nz : (b.W t:ZMod p) ≠ 0) :
    (b.W u:ZMod p) ≠ 0 := by
  have k : b.W t ≡ b.W u [ZMOD (p:ℤ)] := Int.ModEq.refl _ |>.sub (e.mul_left _)
  exact ((ZMod.intCast_eq_intCast_iff ..).mpr k) ▸ nz

theorem lift (hp : p.Prime) (m : p ∈ b.places) : ∃ a, b.permits p a := by
  let T (j : ℕ) := {u : ℤ // Ready p c j u ∧ (b.W u:ZMod p) ≠ 0}
  obtain ⟨t,ht⟩ := m
  have step (j : ℕ) (u : T j) :
      ∃ v : T (j+1), u.val ≡ v.val [ZMOD (p:ℤ)^(j+1)] := by
    obtain ⟨v,hv,e⟩ := step_ready hp u.property.1
    have z := W_keep (e.of_dvd (dvd_pow_self _ (by omega))) u.property.2
    exact ⟨⟨v,hv,z⟩,e⟩
  let seq : ∀ j, T j := Nat.rec ⟨t,ht⟩ (fun j u => (step j u).choose)
  refine ⟨fun j => (seq j).val,fun j => ⟨?_,(seq j).property.2⟩,fun i j hij => ?_⟩
  · exact dvd_trans (dvd_trans (pow_dvd_pow _ (by omega : j ≤ j+1)) (dvd_mul_left _ _))
      (seq j).property.1.2
  induction j,hij using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ j _ ih =>
    exact ih.trans (((step j (seq j)).choose_spec).of_dvd (pow_dvd_pow _ (by omega)))

theorem good_roots (b : Branch n c) :
    ∃ a : ℕ → ℤ, (∀ q, Over b.places q → (q:ℤ) ∣ a q^3-c ∧ IsCoprime (q:ℤ) (b.W (a q))) ∧
      ∀ q r : ℕ, Over b.places r → q ∣ r → a q ≡ a r [ZMOD (q:ℤ)] := by
  let condition (p : ℕ) (f : ℕ → ℤ) := p ∈ b.places → p.Prime → b.permits p f
  have one (p : ℕ) : ∃ f, condition p f := by
    by_cases e : p ∈ b.places ∧ p.Prime
    · obtain ⟨f,hf⟩ := lift e.2 e.1
      exact ⟨f,fun _ _ => hf⟩
    exact ⟨0,fun a b => (e ⟨a,b⟩).elim⟩
  choose f hf using one
  obtain ⟨a,ha⟩ := assemble f
  refine ⟨a,fun q hq => ⟨?_,?_⟩,fun q r hr d => ha.compat
    (fun p mp hp => (hf p mp hp).2) hr d⟩
  · rw [←Int.modEq_iff_dvd]
    apply merge hq.1
    intro p m
    exact (Int.modEq_iff_dvd.mpr
      (((hf p (hq.2 p m) (Nat.prime_of_mem_primeFactors m)).1 _).1)).trans
        (((ha q p m).pow 3).symm)
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  apply Nat.coprime_of_dvd'
  intro p hp d e
  have m := Nat.mem_primeFactors.mpr ⟨hp,d,hq.1.ne'⟩
  have k := hp.factorization_pos_of_dvd hq.1.ne' d
  have z := W_keep ((ha q p m).symm.of_dvd (dvd_pow_self _ k.ne'))
    (((hf p (hq.2 p m) hp).1 _).2)
  exact (cast_unit.mp z e).elim

#print axioms good_roots
end Branch

end Kit

end ThreeCubesResearch.QC

import Dec30QCRayResult
import Dec30QCKitCRT

/-! Keeping the guard polynomial nonzero simultaneously at all denominator primes. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

open Polynomial

theorem choose_local {p : ℕ} (hp : p.Prime) (large : 18 < p)
    (a b d s : ZMod p) (hd : d ≠ 0) (hs : s ≠ 0) :
    ∃ u : ZMod p, rg a b d (s*u^3) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3:ZMod p) ≠ 0 := by
    intro e
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p)
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e))
  let g : (ZMod p)[X] := Polynomial.C s * X^3
  have l : g.natDegree=3 := natDegree_C_mul_X_pow _ _ hs
  have f : (pg a b d).comp g ≠ 0 := by
    intro e
    have t := ((comp_eq_zero_iff.mp e).resolve_left (pg_ne a b h3 hd)).2
    rw [t,natDegree_C] at l
    omega
  by_contra! h
  apply f
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
  · intro x
    simpa [eval_comp,pg_eval,g] using h x
  rw [ZMod.card,natDegree_comp,l]
  have := pg_deg a b d
  omega

theorem choose_res (M : ℕ) (a : ∀ p, ZMod p) (L : ℕ) :
    ∃ t : ℕ, L < t ∧ ∀ p ∈ M.primeFactors, (t:ZMod p) = a p := by
  have nz (p : ℕ) (m : p∈M.primeFactors) : p≠0 :=
    (Nat.prime_of_mem_primeFactors m).ne_zero
  have cp : Set.Pairwise (M.primeFactors:Set ℕ) (fun i j => i.Coprime j) :=
    fun _ hi _ hj ne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr ne
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset (fun p => (a p).val) id M.primeFactors nz cp
  let z := ∏ p ∈ M.primeFactors, p
  have hz : 0 < z := Finset.prod_pos (fun _ m => (Nat.prime_of_mem_primeFactors m).pos)
  refine ⟨x+(L+1)*z,by have := Nat.le_mul_of_pos_right (L+1) hz;omega,?_⟩
  intro p m
  let : NeZero p := ⟨nz p m⟩
  have u : (x:ZMod p)=(a p).val := (ZMod.natCast_eq_natCast_iff ..).mpr (hx p m)
  have v : (z:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (Finset.dvd_prod_of_mem id m)
  rw [Nat.cast_add,Nat.cast_mul,u,v,mul_zero,add_zero,ZMod.natCast_zmod_val]

#print axioms choose_local
#print axioms choose_res

end Kit

end ThreeCubesResearch.QC

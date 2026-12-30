import Dec30QCSolidAlong
import Mathlib.Algebra.Field.ZMod

/-! Uniform small samples over the integers and unit samples modulo sufficiently large primes. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

open Polynomial

namespace Along
variable {d : ℕ} {f : ℤ → ℤ} {a : ℤ}

theorem sample (h : Along d f a) (ha : a ≠ 0) :
    ∃ i : ℕ, i ≤ d ∧ f i ≠ 0 := by
  obtain ⟨P,hp,he,hf⟩ := h
  have hn : P ≠ 0 := by intro e; rw [e,coeff_zero] at he; exact ha he.symm
  by_contra! hc
  let T := (Finset.range (d+1)).image (fun i : ℕ => (i:ℤ))
  have r : T.card ≤ P.natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show t ∈ T from ht)
    apply (mem_roots hn).mpr
    exact (hf i).trans (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have e : T.card=d+1 := by
    unfold T
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => (i:ℤ)) from Int.ofNat_injective),Finset.card_range]
  omega

theorem stable {p : ℕ} (h : Along d f a) {x y : ℤ}
    (he : (x:ZMod p)=(y:ZMod p)) : (f x:ZMod p)=(f y:ZMod p) := by
  obtain ⟨P,_,_,hf⟩ := h
  let k := Int.castRingHom (ZMod p)
  have r : k x=k y := he
  rw [←hf,←hf]
  change k (P.eval x)=k (P.eval y)
  rw [←eval_map_apply,←eval_map_apply,r]

theorem unit {p : ℕ} (hp : p.Prime) (hd : d < p)
    (h : Along d f a) (ha : ¬(p:ℤ) ∣ a) : ∃ i : ℤ, ¬(p:ℤ) ∣ f i := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP,he,hf⟩ := h
  let k := Int.castRingHom (ZMod p)
  have hg : P.map k ≠ 0 := by
    intro e
    have v := congrArg (fun U : Polynomial (ZMod p) => U.coeff d) e
    rw [coeff_map,coeff_zero,he] at v
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp v)
  by_contra! hc
  have r : (Finset.univ : Finset (ZMod p)).card ≤ (P.map k).natDegree := by
    apply card_le_degree_of_subset_roots
    intro t _
    apply (mem_roots hg).mpr
    have e : k (t.val:ℤ)=t := by simp [k]
    change (P.map k).eval t=0
    rw [←e,eval_map_apply,hf]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (hc _)
  rw [Finset.card_univ,ZMod.card] at r
  exact (not_le.mpr hd) (r.trans (natDegree_map_le.trans hP))

end Along

#print axioms Along.sample
#print axioms Along.unit

end Flag.Solid

end ThreeCubesResearch.QC

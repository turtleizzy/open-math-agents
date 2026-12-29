import Mathlib

/-! The cyclic cubic extension for the two companion forms. -/
namespace ThreeCubesResearch.TensorField

open Polynomial
noncomputable section

def poly : ℚ[X] := X^3-C 3*X^2+C 3

theorem deg_poly : poly.natDegree=3 := by unfold poly; compute_degree!

theorem no_int (z : ℤ) (h : z^3-3*z^2+3=0) : False := by
  have h3 : (3:ℤ) ∣ z^3 := ⟨z^2-1,by linear_combination h⟩
  obtain ⟨k,rfl⟩ := (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h3
  have : 9*(k^3-k^2)+1=0 := by
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination h
  omega

theorem irreducible : Irreducible poly := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg_poly];decide)
  intro x hx
  have he : x^3-3*x^2+3=0 := by simpa [IsRoot,poly] using hx
  have hi : ∃ z : ℤ, (z:ℚ)=x := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    let c : Cubic ℤ := ⟨1,-3,0,3⟩
    refine ⟨c.toPoly,Cubic.monic_of_a_eq_one rfl,?_⟩
    simp only [c,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    linear_combination he
  obtain ⟨z,rfl⟩ := hi
  exact no_int z (by exact_mod_cast he)

instance irFact : Fact (Irreducible poly) := ⟨irreducible⟩
abbrev K := AdjoinRoot poly
def α : K := AdjoinRoot.root poly

theorem eval_poly {R : Type*} [CommRing R] (i : ℚ →+* R) (x : R) :
    eval₂ i x poly=x^3-3*x^2+3 := by
  rw [poly,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_pow,eval₂_X,eval₂_C,map_ofNat]

theorem root_eq : α^3-3*α^2+3=0 := by
  have h := AdjoinRoot.eval₂_root poly
  change eval₂ _ α poly=0 at h
  rwa [eval_poly] at h

theorem conjugate_eq : (α^2-2*α)^3-3*(α^2-2*α)^2+3=0 := by
  linear_combination (α^3-3*α^2+1)*root_eq

def σ : K →+* K := AdjoinRoot.lift (AdjoinRoot.of poly) (α^2-2*α) (by
  rw [eval_poly]
  exact conjugate_eq)

theorem sigma_root : σ α=α^2-2*α := AdjoinRoot.lift_root _

theorem sigma_twice : σ (σ α)=3+α-α^2 := by
  rw [sigma_root,map_sub,map_pow,map_mul,map_ofNat,sigma_root]
  linear_combination (α-1)*root_eq

theorem real_place : Nonempty (K →+* ℝ) := by
  let f : ℝ → ℝ := fun x => x^3-3*x^2+3
  have h := intermediate_value_Icc (f:=f) (by norm_num : (-1:ℝ) ≤ 0) (by unfold f;fun_prop)
  obtain ⟨x,_,hx⟩ := h (by norm_num [Set.mem_Icc,f] : (0:ℝ) ∈ Set.Icc (f (-1)) (f 0))
  refine ⟨AdjoinRoot.lift (algebraMap ℚ ℝ) x ?_⟩
  rw [eval_poly]
  exact hx

#print axioms irreducible
#print axioms root_eq
#print axioms sigma_twice
#print axioms real_place
end

end ThreeCubesResearch.TensorField

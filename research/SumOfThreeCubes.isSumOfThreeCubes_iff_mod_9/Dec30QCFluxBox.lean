import Dec30QCFluxReduce

/-! Integer coefficient boxes and an elementary pigeonhole bound for rational-valued measurements. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {B h T : ℕ}
abbrev Vec (d B : ℕ) := Fin d → Fin (B+1)

def poly (u : Vec d B) : Poly :=
  ∑ i : Fin d, C ((u i).val:ℚ) * X^i.val

theorem poly_coeff (z : Vec d B) (i : Fin d) :
    (poly z).coeff i.val=(z i).val := by
  unfold poly
  rw [finsetSum_coeff,Finset.sum_eq_single i,coeff_C_mul_X_pow,if_pos rfl]
  · intro j _ h
    rw [coeff_C_mul_X_pow,if_neg (show i.val≠j.val by exact fun e => h (Fin.ext e.symm))]
  · simp

theorem poly_out (z : Vec d B) {k : ℕ} (hk : d≤k) :
    (poly z).coeff k=0 := by
  unfold poly
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  exact (coeff_C_mul_X_pow _ _ _).trans (if_neg (by omega : k ≠ j.val))

theorem poly_degree (z : Vec d B) (hd : 0 < d) : (poly z).natDegree < d := by
  have h : (poly z).natDegree ≤ d-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    exact fun k hk => poly_out z (by omega)
  omega

theorem poly_range (z : Vec d B) (i : ℕ) :
    (poly z).coeff i∈ZQ ∧ 0 ≤ (poly z).coeff i ∧ (poly z).coeff i ≤ B := by
  by_cases hi : i < d
  · let j : Fin d := ⟨i,hi⟩
    change (poly z).coeff j.val∈ZQ ∧ 0 ≤ (poly z).coeff j.val ∧ (poly z).coeff j.val ≤ B
    rw [poly_coeff]
    exact ⟨by simp,Nat.cast_nonneg _,by exact_mod_cast Nat.le_of_lt_succ (z j).isLt⟩
  rw [poly_out z (by omega)]
  simp

theorem poly_whole (z : Vec d B) : Whole (poly z) := fun i => (poly_range z i).1

theorem poly_bound (z : Vec d B) (i : ℕ) : |(poly z).coeff i| ≤ B := by
  obtain ⟨-,lo,hi⟩ := poly_range z i
  rwa [abs_of_nonneg lo]

theorem poly_injective : Function.Injective (poly (d:=d) (B:=B)) := by
  intro z t e
  funext i
  have h := congrArg (fun P : Poly => P.coeff i.val) e
  simpa only [poly_coeff,Nat.cast_inj,Fin.val_inj] using h

theorem diff_bound (z t : Vec d B) (i : ℕ) :
    |(poly z-poly t).coeff i| ≤ B := by
  obtain ⟨-,zl,zu⟩ := poly_range z i
  obtain ⟨-,tl,tu⟩ := poly_range t i
  rw [coeff_sub,abs_le]
  constructor <;> linarith

theorem pigeon {α : Type*} [Fintype α] (f : α → Fin h → ℚ)
    (hi : ∀ x j, f x j ∈ ZQ)
    (hs : ∀ x j, |f x j| ≤ B)
    (hc : (2*B+1)^h < Fintype.card α) :
    ∃ x y, x≠y ∧ ∀ j, f x j=f y j := by
  have hex (x : α) (j : Fin h) : ∃ n : ℤ, f x j=n := by
    obtain ⟨n,e⟩ := hi x j
    exact ⟨n,e.symm⟩
  choose a e using hex
  have bd (x : α) (j : Fin h) : -(B:ℤ) ≤ a x j ∧ a x j ≤ (B:ℤ) := by
    have hu := hs x j
    rw [e,abs_le] at hu
    exact_mod_cast hu
  let F : α → Fin h → Fin (2*B+1) := fun x j =>
    ⟨(a x j + B).toNat,by have := bd x j; omega⟩
  obtain ⟨x,y,hxy,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt F
    (by simpa [Fintype.card_fun] using hc)
  refine ⟨x,y,hxy,fun j => ?_⟩
  have h := congrArg Fin.val (congrFun hf j)
  change (a x j + B).toNat = (a y j + B).toNat at h
  rw [e,e]
  have := bd x j
  have := bd y j
  exact_mod_cast (show a x j=a y j by omega)

#print axioms poly_injective
#print axioms pigeon

end
end Flux

end ThreeCubesResearch.QC

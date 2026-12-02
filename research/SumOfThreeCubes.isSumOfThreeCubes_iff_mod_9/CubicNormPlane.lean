import CubicNormCounting
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ThreeCubesResearch.Singer
open Finset

private theorem cubic_character (M : Type*) [CommGroup M] [Fintype M] [IsCyclic M]
    (h : 3∣Nat.card M) : ∃ χ : M →* Multiplicative (ZMod 3), Function.Surjective χ ∧
      ∀ x : M, χ x=1 → ∃ y : M, y^3=x := by
  let e := zmodCyclicMulEquiv (G:=M) inferInstance
  let π := ZMod.castHom h (ZMod 3)
  let f := AddMonoidHom.toMultiplicative π.toAddMonoidHom
  refine ⟨f.comp e.symm.toMonoidHom,?_ ,?_⟩
  · intro a
    obtain ⟨z,hz⟩ := ZMod.castHom_surjective h (Multiplicative.toAdd a)
    exact ⟨e (Multiplicative.ofAdd z),by simpa [f,π] using congrArg Multiplicative.ofAdd hz⟩
  · intro x hx
    obtain ⟨i,hi⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (e.symm x))
    change f (e.symm x)=1 at hx
    have hχ : π (i:ZMod (Nat.card M))=0 := by
      rw [hi]
      exact congrArg Multiplicative.toAdd hx
    have d : (3:ℤ)∣i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd i 3).1 (by simpa [π] using hχ)
    obtain ⟨j,ij⟩ := d
    refine ⟨e (Multiplicative.ofAdd (j:ZMod (Nat.card M))),?_⟩
    apply e.symm.injective
    rw [map_pow,e.symm_apply_apply]
    apply Multiplicative.toAdd.injective
    change 3 • (j:ZMod (Nat.card M))=_
    rw [←hi,ij]
    push_cast
    simp [nsmul_eq_mul]

noncomputable def planeUnits {K E : Type*} [Field K] [Field E] [Algebra K E] [Fintype E]
    (L : Submodule K E) : Finset Eˣ := by classical exact univ.filter fun x : Eˣ => (x:E)∈L

private theorem mem_planeUnits {K E : Type*} [Field K] [Field E] [Algebra K E] [Fintype E]
    (L : Submodule K E) (x : Eˣ) : x∈planeUnits L ↔ (x:E)∈L := by
  classical simp [planeUnits]

private theorem plane_card {K E : Type*} [Field K] [Field E] [Algebra K E] [Fintype K]
    [Fintype E] (L : Submodule K E) :
    (planeUnits L).card = (Fintype.card K)^(Module.finrank K L)-1 := by
  classical
  let := Fintype.ofFinite L
  let e : ↥(planeUnits L) ≃ {x : L // x≠0} := {
    toFun := fun x => ⟨⟨(x.val:E),(mem_planeUnits L x.val).1 x.property⟩,fun h =>
      x.val.ne_zero (congrArg Subtype.val h)⟩
    invFun := fun x => ⟨Units.mk0 x.val.val (fun h => x.property (Subtype.ext h)),
      (mem_planeUnits ..).2 x.val.property⟩
    left_inv := fun _ => Subtype.ext (Units.ext rfl)
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  rw [←Fintype.card_coe,Fintype.card_congr e,Fintype.card_subtype_compl]
  simp [Module.card_eq_pow_finrank (K:=K) (V:=L)]

open Classical in
private theorem plane_overlap {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype K] [Fintype E] [FiniteDimensional K E] (L : Submodule K E)
    (hL : Module.finrank K L=2) (hE : Module.finrank K E=3) (t : Eˣ) :
    Fintype.card K-1≤((planeUnits L).filter (fun x => t*x∈planeUnits L)).card := by
  classical
  let f : E →ₗ[K] E := {
    toFun := fun x => (t⁻¹:Eˣ)*x
    map_add' := fun _ _ => mul_add ..
    map_smul' := fun r x => by simp [Algebra.smul_def,mul_left_comm] }
  have fi : Function.Injective f := by
    intro a b eq
    exact mul_left_cancel₀ (t⁻¹).ne_zero eq
  let M := L.map f
  have hM : Module.finrank K M=2 := (Submodule.equivMapOfInjective f fi L).finrank_eq.symm.trans hL
  let I := L ⊓ M
  have ge : 1≤Module.finrank K I := by
    have dim := L.finrank_sup_add_finrank_inf_eq M
    have hd := (L ⊔ M).finrank_le
    change 1≤Module.finrank K ↥(L ⊓ M)
    omega
  have hq : 1≤Fintype.card K := Fintype.card_pos
  have le : (planeUnits I).card≤((planeUnits L).filter (fun x => t*x∈planeUnits L)).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨xl,m⟩ := (mem_planeUnits I x).1 hx
    obtain ⟨b,bl,be⟩ := m
    apply mem_filter.mpr
    refine ⟨(mem_planeUnits ..).2 xl,(mem_planeUnits ..).2 ?_⟩
    change (t:E)*(x:E)∈L
    rw [←be]
    change (t:E)*((t⁻¹:Eˣ)*b)∈L
    simpa [←mul_assoc] using bl
  rw [plane_card] at le
  exact (Nat.sub_le_sub_right (by simpa using Nat.pow_le_pow_right hq ge) 1).trans le

private theorem chi_fiber {G : Type*} [Group G] [Fintype G]
    (χ : G→*Multiplicative (ZMod 3)) (onto : Function.Surjective χ) :
    3*(univ.filter (fun g => Multiplicative.toAdd (χ g)=1)).card=Fintype.card G := by
  classical
  have e (r : Multiplicative (ZMod 3)) : (univ.filter (fun g => χ g=r)).card =
      (univ.filter (fun g => Multiplicative.toAdd (χ g)=1)).card :=
    MonoidHom.card_fiber_eq_of_mem_range χ (onto r) (onto (Multiplicative.ofAdd 1))
  have total : (univ : Finset G).card = ∑ r : Multiplicative (ZMod 3), (univ.filter (fun g => χ g=r)).card :=
    Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=χ) (by simp)
  rw [Finset.card_univ] at total
  simp_rw [e] at total
  simpa [Fintype.card_multiplicative,ZMod.card] using total.symm


theorem norm_on_plane {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype K] [Fintype E] [FiniteDimensional K E] (L : Submodule K E)
    (hL : Module.finrank K L=2) (hE : Module.finrank K E=3) (h3 : 3∣Fintype.card K-1)
    (r : K) (hr : r≠0) : ∃ x∈L, Algebra.norm K x=r := by
  classical
  have hi : 3∣Nat.card Kˣ := by rw [Nat.card_units,Nat.card_eq_fintype_card]; exact h3
  obtain ⟨f,fs,fk⟩ := cubic_character Kˣ hi
  let N := Units.map (Algebra.norm K (S:=E))
  let χ := f.comp N
  have sur := fs.comp (FiniteField.unitsMap_norm_surjective K E)
  let u := Units.mk0 r hr
  have c1 := chi_fiber χ sur
  rw [Fintype.card_units,Module.card_eq_pow_finrank (K:=K) (V:=E),hE] at c1
  obtain ⟨w,hw,cw⟩ := three_colors (fun x => Multiplicative.toAdd (χ x)) (fun x y =>
    congrArg Multiplicative.toAdd (map_mul χ x y)) (planeUnits L) (Fintype.card K)
      Fintype.one_lt_card (by rw [plane_card,hL]) c1 (plane_overlap L hL hE) ((f u).toAdd)
  obtain ⟨c,hc⟩ := fk (u/(N w)) (by
    rw [map_div]
    apply div_eq_one.mpr
    exact (Multiplicative.toAdd.injective cw).symm)
  use (c:K) • (w:E),L.smul_mem _ ((mem_planeUnits L w).1 hw)
  rw [Algebra.smul_def,map_mul,Algebra.norm_algebraMap,hE]
  have unit := (mul_eq_of_eq_div hc)
  exact congrArg Units.val unit

#print axioms norm_on_plane
end ThreeCubesResearch.Singer

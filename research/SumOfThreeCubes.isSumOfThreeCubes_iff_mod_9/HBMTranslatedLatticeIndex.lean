import HBMTranslatedLatticeBox
import Mathlib.GroupTheory.Index

/-! Exact coset density in a cube of side m for any integral lattice of
index m, and the corresponding upper bound in every translated cube. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLatticeIndex
open Finset HBMTranslatedGridParseval HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ} [NeZero m]

def row (f : Vec→+G) (i : Fin 3) : ℤ→+G :=
  f.comp (LinearMap.single ℤ (fun _ : Fin 3 => ℤ) i).toAddMonoidHom

omit [NeZero m] in
theorem row_annihilates (f : Vec→+G) (i : Fin 3) (size : Fintype.card G=m) : row f i m=0 := by
  rw [show (m:ℤ)=m • (1:ℤ) by simp,map_nsmul,←size,card_nsmul_eq_zero]

def modhom (f : Vec→+G) (size : Fintype.card G=m) : Grid m 3→+G where
  toFun x := ∑ i,ZMod.lift m ⟨row f i,row_annihilates f i size⟩ (x i)
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

theorem on_residue (f : Vec→+G) (size : Fintype.card G=m) (v : Vec) :
    modhom f size (residue m v)=f v := by
  simp only [modhom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,residue,ZMod.lift_coe,row,
    AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,LinearMap.single_apply]
  rw [←map_sum,univ_sum_single]

theorem kernel_size (f : Vec→+G) (size : Fintype.card G=m) (sur : Function.Surjective f) :
    (univ.filter (fun x : Grid m 3 => modhom f size x=0)).card=m^2 := by
  classical
  let φ := modhom f size
  have onto : Function.Surjective φ := by
    intro g
    obtain ⟨v,rfl⟩ := sur g
    exact ⟨residue m v,on_residue f size v⟩
  have eq := φ.ker.index_mul_card
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr onto] at eq
  have topcard : Nat.card (⊤ : AddSubgroup G)=m := by simpa [Nat.card_eq_fintype_card] using size
  rw [topcard,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
  have k : Fintype.card φ.ker = m^2 := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos m)
    rw [eq];simp [Grid,ZMod.card];ring
  have dis : (univ.filter (fun x : Grid m 3 => φ x=0)).card=Fintype.card φ.ker := by
    simp only [Fintype.card_subtype,AddMonoidHom.mem_ker]
  exact dis.trans k

theorem zero_box {S : ℕ} (f : Vec→+G) (size : Fintype.card G=m) (sur : Function.Surjective f)
    (z : Vec) (U : Finset Vec) (bounds : ∀ v∈U,∀ i,z i≤v i ∧ v i<z i+S)
    (all : ∀ v∈U,f v=0) : U.card≤(S/m+1)^3*m^2 := by
  classical
  let R := univ.filter (fun x : Grid m 3 => modhom f size x=0)
  rw [←kernel_size f size sur]
  exact HBMTranslatedLatticeBox.box z U bounds R (fun v hv =>
    mem_filter.2 ⟨mem_univ _,(on_residue f size v).trans (all v hv)⟩)

#print axioms kernel_size
#print axioms zero_box
end ThreeCubesResearch.HBMTranslatedLatticeIndex

import HBMTranslatedHeckePeriodicAngularVolume

/-! The proportion of residues lying in a finite-index cubic sublattice
is exactly the reciprocal of its index. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePeriodicSublattice
open Finset HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT HBMTranslatedHeckeResidueGrid
open scoped Classical

abbrev Grid (m : ℕ) := Fin 3→ZMod m

def project (m : ℕ) : Vec→+Grid m where
  toFun:=residue m
  map_zero':=by ext;simp [residue]
  map_add' x y:=by ext;simp [residue]

theorem onto (m : ℕ) [NeZero m] : Function.Surjective (project m) :=
  fun r => ⟨lift m r,residue_lift m r⟩

theorem kernel (L : AddSubgroup Vec) {m : ℕ} (index : L.index=m) : (project m).ker≤L := by
  intro z hz
  have hz0 : project m z=0 := hz
  have div (i : Fin 3) : (m:ℤ)∣z i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hz0 i)
  let w : Vec:=fun i => z i/(m:ℤ)
  have eq : m • w=z := by ext i;change (m:ℤ)*(z i/m)=z i;exact Int.mul_ediv_cancel' (div i)
  have h:=L.nsmul_index_mem w
  rwa [index,eq] at h

theorem detect (L : AddSubgroup Vec) {m : ℕ} (index : L.index=m) (z : Vec) :
    project m z∈L.map (project m) ↔ z∈L := by
  constructor
  · rintro ⟨v,hv,eq⟩
    have inker : z-v∈(project m).ker := by change project m (z-v)=0;rw [map_sub,eq,sub_self]
    simpa using L.add_mem (kernel L index inker) hv
  · exact fun h => ⟨z,h,rfl⟩

theorem size (L : AddSubgroup Vec) {m : ℕ} [NeZero m] (index : L.index=m) :
    Nat.card (L.map (project m))*m=m^3 := by
  have ni := (L.index_map_eq (onto m) (kernel L index)).trans index
  calc
    _ = Nat.card (L.map (project m))*(L.map (project m)).index := congrArg _ ni.symm
    _ = Nat.card (Grid m) := (L.map (project m)).card_mul_index
    _ = _ := by rw [Nat.card_eq_fintype_card];simp [Grid,Fintype.card_pi]

#print axioms detect
#print axioms size
end ThreeCubesResearch.HBMTranslatedHeckePeriodicSublattice

import HBMTranslatedSmallDivisor
import Mathlib.Data.Nat.ModEq

/-! Exact parametrization of a translated box after a common positive
coordinate divisor is imposed. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedScaledBox
open scoped Classical
open Finset HBMTranslatedRectangle HBMTranslatedStrippedRoots HBMTranslatedSmallDivisor

def spanLen (X m v : ℕ) : ℕ := if v<X then (X-1-v)/m+1 else 0

private theorem index_lt {X m v j : ℕ} (mp : 0 < m) :
    j<spanLen X m v ↔ v+m*j<X := by
  by_cases h : v<X
  · rw [spanLen,if_pos h,Nat.lt_succ_iff,Nat.le_div_iff_mul_le mp,Nat.mul_comm j m]
    omega
  · simp [spanLen,h,show ¬v+m*j<X by omega]

/-- The indices in one residue class in a finite interval are exactly
one consecutive progression, with its length determined by the endpoints. -/
def indexEquiv (X : ℕ) {m v : ℕ} (mp : 0 < m) (vm : v < m) :
    Fin (spanLen X m v) ≃ {i : Fin X // i.val%m=v} where
  toFun j := ⟨⟨v+m*j.val,(index_lt mp).1 j.2⟩,by simp [Nat.mod_eq_of_lt vm]⟩
  invFun i := ⟨i.val.val/m,(index_lt mp).2 (by
    have h := Nat.mod_add_div i.val.val m
    rw [i.property] at h
    exact h.trans_lt i.val.isLt)⟩
  left_inv j := Fin.ext (by simp [Nat.add_mul_div_left,mp,Nat.div_eq_of_lt vm])
  right_inv i := Subtype.ext (Fin.ext (by change v+m*(i.val.val/m)=i.val.val;have h := Nat.mod_add_div i.val.val m;rw [i.property] at h;exact h))

/-- First eligible index in the side r+M[0,X) for the divisor m. -/
def start (m M : ℕ) (r : ℤ) (h : IsUnit (M:ZMod m)) : ℕ :=
  (-(↑(h.unit⁻¹):ZMod m)*(r:ZMod m)).val

theorem start_iff {m M : ℕ} (mp : 0 < m) (r : ℤ) (unit : IsUnit (M:ZMod m)) (i : ℕ) :
    (m:ℤ)∣r+(M:ℤ)*i ↔ i%m=start m M r unit := by
  let : NeZero m := ⟨mp.ne'⟩
  let v := -(↑(unit.unit⁻¹):ZMod m)*(r:ZMod m)
  have unit_eq : (M:ZMod m)*(↑(unit.unit⁻¹):ZMod m)=1 := by
    exact (congrArg (fun z : ZMod m => z*(↑(unit.unit⁻¹):ZMod m)) unit.unit_spec).symm.trans (by simp)
  have rv : (M:ZMod m)*v= -(r:ZMod m) := by
    change _*(-_*_)=_
    rw [neg_mul,mul_neg,←mul_assoc,unit_eq,one_mul]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have val : i%m=start m M r unit ↔ (i:ZMod m)=v := by
    change i%m=v.val ↔ _
    rw [←ZMod.val_natCast]
    exact ⟨fun h => ZMod.val_injective m h,congrArg ZMod.val⟩
  rw [val]
  constructor
  · intro h
    apply unit.mul_right_inj.1
    rw [rv]
    linear_combination h
  · intro h
    rw [h,rv,add_neg_cancel]

theorem first_eq {m M : ℕ} (mp : 0 < m) (r : ℤ) (u : IsUnit (M:ZMod m)) :
    let i := start m M r u
    r+(M:ℤ)*i=(m:ℤ)*((r+(M:ℤ)*i)/(m:ℤ)) := by
  let : NeZero m := ⟨mp.ne'⟩
  let i := start m M r u
  have lt : i < m := ZMod.val_lt _
  exact (Int.mul_ediv_cancel' ((start_iff mp r u i).2 (Nat.mod_eq_of_lt lt))).symm

def Residues (X m M : ℕ) (r : ℤ) := {i : Fin X // (m:ℤ)∣r+(M:ℤ)*i.val}

noncomputable instance (X m M) (r : ℤ) : Fintype (Residues X m M r) := inferInstanceAs (Fintype (Subtype _))

def sideEquiv (X : ℕ) {m M : ℕ} (mp : 0 < m) (r : ℤ) (u : IsUnit (M:ZMod m)) :
    Fin (spanLen X m (start m M r u)) ≃ Residues X m M r :=
  letI : NeZero m := ⟨mp.ne'⟩
  (indexEquiv X mp (ZMod.val_lt _)).trans
    (Equiv.subtypeEquivRight (fun i : Fin X => (start_iff mp r u i.val).symm))

/-- The minimum representative supplies the actual affine coordinate divided
by m, and every subsequent representative increments this quotient by M. -/
theorem along {X m M : ℕ} (mp : 0 < m) (r : ℤ) (u : IsUnit (M:ZMod m))
    (j : Fin (spanLen X m (start m M r u))) :
    r+(M:ℤ)*(sideEquiv X mp r u j).val.val=
      (m:ℤ)*((r+(M:ℤ)*start m M r u)/(m:ℤ)+(M:ℤ)*j.val) := by
  change r+(M:ℤ)*((start m M r u+m*j.val:ℕ):ℤ)=_
  push_cast
  have h := first_eq mp r u
  change r+(M:ℤ)*(start m M r u:ℕ)=(m:ℤ)*((r+(M:ℤ)*start m M r u)/(m:ℤ)) at h
  linear_combination h

#print axioms start_iff
#print axioms along
end ThreeCubesResearch.HBMTranslatedScaledBox

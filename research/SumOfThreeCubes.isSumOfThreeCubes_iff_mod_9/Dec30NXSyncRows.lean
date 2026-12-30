import Dec30NXSyncSigned

/-! Indexing all local pairs at a fixed third coordinate by a finite type. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {n m s x y u v : ℤ}

abbrev Indices (m : ℤ) := Fin m.natAbs × Fin m.natAbs

def point {m : ℤ} (i : Indices m) : Eis := ⟨i.1.val,i.2.val⟩

abbrev Rows (n m s : ℤ) := {i : Indices m // Target n m s (point i)}


theorem target_iff : Target n m s ⟨x,y⟩ ↔ x^3+y^3+s^3 ≡ n [ZMOD m] := by
  unfold Target mark
  rw [norm_formula]
  dsimp
  rw [show s^3+(x+y)*(x^2-x*y+y^2)=x^3+y^3+s^3 by ring]

def residue (hm : m≠0) (x : ℤ) : Fin m.natAbs :=
  ⟨(x%m).toNat,by
    have i := Int.emod_nonneg x hm
    have j := Int.emod_lt_abs x hm
    exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg i,Int.natCast_natAbs]; exact j)⟩

theorem residue_eq (hm : m≠0) (x : ℤ) : x ≡ ((residue hm x).val:ℤ) [ZMOD m] := by
  simp [residue,Int.toNat_of_nonneg (Int.emod_nonneg x hm), Int.ModEq]

def index (hm : m≠0) (h : x^3+y^3+s^3 ≡ n [ZMOD m]) : Rows n m s :=
  ⟨(residue hm x,residue hm y),
    target_iff.mpr (((((residue_eq hm x).pow 3).add
      ((residue_eq hm y).pow 3)).add_right (s^3)).symm.trans h)⟩

theorem index_eq (hm : m≠0) (h : x^3+y^3+s^3 ≡ n [ZMOD m]) :
    EqE m ⟨x,y⟩ (point (index hm h).val) := ⟨residue_eq hm _,residue_eq hm _⟩

theorem index_ne (hm : m≠0) (h : x^3+y^3+s^3 ≡ n [ZMOD m]) (k : u^3+v^3+s^3 ≡ n [ZMOD m])
    (t : ¬(x ≡ u [ZMOD m] ∧ y ≡ v [ZMOD m])) : index hm h≠index hm k := by
  intro l
  have i := index_eq hm h
  rw [l] at i
  have j := i.trans (index_eq hm k).symm
  exact t ⟨j.re,j.im⟩

#print axioms index_eq
#print axioms index_ne

end Sync

end ThreeCubesResearch.NX

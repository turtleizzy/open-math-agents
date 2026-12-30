import Dec30LBCombine
import Dec29FXMeshPlane

/-! A collision label of the right density for a line in arbitrary coordinates. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {i j : Fin q}

def label (P : ℕ → Vec) (q : ℕ) (X : Vec) (i : Fin q) : Fin 3 → ZMod q :=
  fun k => ↑(X k + (i.val:ℤ)*P q k)

theorem label_line (h : label P q X i = label P q Y j) :
    FX.Mesh.congr q (X-Y) (((j.val:ℤ)-i.val) • P q) := by
  intro k
  have e := (ZMod.intCast_eq_intCast_iff ..).mp
    (show ((X k+(i.val:ℤ)*P q k:ℤ):ZMod q) = ((Y k+(j.val:ℤ)*P q k:ℤ):ZMod q)
    from congrFun h k)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [show X k-Y k-((j.val:ℤ)-i.val)*P q k =
      X k+(i.val:ℤ)*P q k-(Y k+(j.val:ℤ)*P q k) by ring]
  exact e.symm.dvd

theorem label_inj (h : label P q X i = label P q X j)
    (e : dot U (P q) ≡ 1 [ZMOD (q:ℤ)]) : i = j := by
  have w : (q:ℤ) ∣ (j.val:ℤ)-i.val := by
    apply unit_cancel e
    intro k
    simpa [Pi.zero_apply] using label_line h k
  exact Fin.ext ((Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr w)).eq_of_lt_of_lt i.isLt j.isLt)

#print axioms label_inj

end
end ThreeCubesResearch.LB

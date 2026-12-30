import Dec30RNCharge

/-! Translations on pairs of digits and the order of the common stride. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


def shift (j : Fin L) (k : ℤ) : Fin L := by
  let : NeZero L := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
  exact ⟨((j.val:ZMod L)+k).val,ZMod.val_lt _⟩

theorem shift_eq (j : Fin L) (k : ℤ) :
    ((shift j k).val:ℤ) ≡ (j.val:ℤ)+k [ZMOD (L:ℤ)] := by
  let : NeZero L := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  simp [shift]

theorem shift_inj (k : ℤ) : Function.Injective (fun x : Fin L => shift x k) := by
  intro x y e
  have f := (shift_eq x k).symm
  rw [show shift x k = shift y k from e] at f
  have h := Int.ModEq.add_right_cancel' _ (f.trans (shift_eq y k))
  exact Fin.ext ((Int.natCast_modEq_iff.mp h).eq_of_lt_of_lt x.isLt y.isLt)

def move (r s : ℤ) (x : K.Sample L) (i : Fin (K.S d)) : K.Sample L :=
  (x.1,shift x.2.1 (r*i.val),shift x.2.2 (s*i.val))

theorem move_inj (r s : ℤ) (i : Fin (K.S d)) :
    Function.Injective (fun x : K.Sample L => move r s x i) := by
  intro x y e
  simp only [move,Prod.mk.injEq] at e
  exact Prod.ext e.1 (Prod.ext (shift_inj (r*i.val) e.2.1)
    (shift_inj (s*i.val) e.2.2))

theorem recover_step (hd : 0 < d) {i j : Fin (K.S d)}
    (e : (K.M:ℤ)*i.val ≡ (K.M:ℤ)*j.val [ZMOD (d:ℤ)]) : i=j := by
  have f := Int.ModEq.cancel_left_div_gcd (show 0 < (d:ℤ) by positivity) e
  rw [Int.gcd_natCast_natCast,← Int.natCast_ediv,Int.natCast_modEq_iff] at f
  exact Fin.ext (f.eq_of_lt_of_lt i.isLt j.isLt)

#print axioms move_inj
#print axioms recover_step

end
end ThreeCubesResearch.RN

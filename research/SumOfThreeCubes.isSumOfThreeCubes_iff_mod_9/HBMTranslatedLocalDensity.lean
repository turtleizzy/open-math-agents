import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The primitive-vector counting factor ν/(p+1) underlying HBM (2004),
Lemma 2.4(iv). Here ν counts the affine roots of the reduced cubic at a
prime not dividing its leading coefficient. -/
namespace ThreeCubesResearch.HBMTranslatedLocalDensity
open Polynomial
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def form (a b c d : F) (x y : F) := a*x^3+b*x^2*y+c*x*y^2+d*y^3
abbrev Roots (a b c d : F) := {t : F // form a b c d t 1=0}
abbrev PrimitiveZeros (a b c d : F) :=
  {v : F×F // v≠0 ∧ form a b c d v.1 v.2=0}

private theorem y_ne {a b c d : F} (ha : a≠0) (v : PrimitiveZeros a b c d) : v.1.2≠0 := by
  intro h
  have e := v.2.2
  simp [form,h,ha] at e
  exact v.2.1 (Prod.ext e h)

noncomputable def rays {a b c d : F} (ha : a≠0) :
    PrimitiveZeros a b c d ≃ Roots a b c d × Fˣ where
  toFun v := (⟨v.1.1/v.1.2,by
    have h := y_ne ha v
    have eq := v.2.2
    dsimp only [form] at eq ⊢
    field_simp [h]
    linear_combination eq⟩,Units.mk0 v.1.2 (y_ne ha v))
  invFun v := ⟨((v.2:F)*v.1.1,(v.2:F)),by
    constructor
    · intro e
      exact v.2.ne_zero (congrArg Prod.snd e)
    · have eq := v.1.2
      dsimp only [form] at eq ⊢
      linear_combination (v.2:F)^3*eq⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · change v.1.2*(v.1.1/v.1.2)=v.1.1
      field_simp [y_ne ha v]
    · rfl
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      change (v.2:F)*v.1.1/(v.2:F)=v.1.1
      field_simp [v.2.ne_zero]
    · exact Units.ext rfl

theorem primitive_count {a b c d : F} (ha : a≠0) :
    Fintype.card (PrimitiveZeros a b c d)=Fintype.card (Roots a b c d)*(p-1) := by
  rw [Fintype.card_congr (rays ha),Fintype.card_prod,Fintype.card_units,ZMod.card]

theorem at_most_three {a b c d : F} (ha : a≠0) : Fintype.card (Roots a b c d)≤3 := by
  let f : F[X] := C a*X^3+C b*X^2+C c*X+C d
  have deg : f.natDegree=3 := by dsimp only [f]; compute_degree!
  have hn : f≠0 := by intro e; simp [e] at deg
  let inc (u : Roots a b c d) : f.roots.toFinset :=
    ⟨u.1,Multiset.mem_toFinset.2 ((mem_roots hn).2 (by simpa [f,Polynomial.IsRoot,form] using u.2))⟩
  have hi : Function.Injective inc := fun _ _ e => Subtype.ext (congrArg (fun v : f.roots.toFinset => (v.1 : F)) e)
  have h := Fintype.card_le_of_injective inc hi
  rw [Fintype.card_coe] at h
  exact h.trans (f.roots.toFinset_card_le.trans ((card_roots' f).trans_eq deg))

theorem primitive_density {a b c d : F} (ha : a≠0) :
    (Fintype.card (PrimitiveZeros a b c d):ℚ)/((p:ℚ)^2-1)=
      (Fintype.card (Roots a b c d):ℚ)/(p+1) := by
  have hp : 1<p := (Fact.out : p.Prime).one_lt
  have hp' : (1:ℚ)<p := by exact_mod_cast hp
  rw [primitive_count ha,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
  field_simp [show (p:ℚ)^2-1≠0 by nlinarith,show (p:ℚ)+1≠0 by linarith]
  ring

#print axioms at_most_three
#print axioms primitive_density
end ThreeCubesResearch.HBMTranslatedLocalDensity

import Dec30LFRegular
import Dec30LFForbidden

/-! A regular mark cuts out a single specified residue class and one dot-product congruence. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


def Regular (B : ℕ) (n z : ℤ) (V : Vec) :=
  IsUnit (n:ZMod B) ∧ IsUnit (den (n:ZMod B) (z:ZMod B) (V 0) (V 1) (V 2))

def Index (B : ℕ) (n z : ℤ) (V X : Vec) :=
  let v : Point B := fun i => V i
  let D := den (n:ZMod B) (z:ZMod B) (v 0) (v 1) (v 2)
  D*(X 0:ZMod B) = num (n:ZMod B) z (v 0) (v 1) (v 2) ∧
  D*(X 1:ZMod B) = num (n:ZMod B) z (v 1) (v 2) (v 0) ∧
  D*(X 2:ZMod B) = num (n:ZMod B) z (v 2) (v 0) (v 1)

omit [NeZero q] in
theorem Mark.simple (m : Mark n C L q B V z) (r : Regular B n z V) :
    dual (n:ZMod B) z (V 0) (V 1) (V 2)=0 := by
  apply (r.1.pow 8).mul_right_inj.mp
  rw [mul_zero]
  have t := (dvd_pow_self (B:ℤ) (by decide : (2:ℕ) ≠ 0)).trans m.dual_eq
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at t
  unfold dual disc quad at t ⊢
  push_cast at t
  exact t

omit [NeZero q] in
theorem Mark.cuts_iff (m : Mark n C L q B V z) (r : Regular B n z V)
    (f : (L:ℤ)^2 ∣ cube X-n) :
    Cuts n q B V z X ↔ (q:ℤ)*B ∣ dot V X-z ∧ Index B n z V X := by
  have c := m.sub.trans m.top
  have g : (n:ZMod B)=(X 0:ZMod B)^3+(X 1:ZMod B)^3+(X 2:ZMod B)^3 := by
    have y := (Int.natCast_dvd_natCast.mpr c).trans
      ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans f)
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at y
    unfold cube at y
    push_cast at y
    exact (sub_eq_zero.mp y).symm
  unfold Cuts
  refine and_congr_right fun _ => ?_
  have h (i) : (B:ℤ) ∣ n*V i-z*(X i)^2 ↔
      (n:ZMod B)*(V i:ZMod B)=(z:ZMod B)*(X i:ZMod B)^2 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  simp [h,Fin.forall_fin_succ]
  exact contact_iff g r.1 (m.simple r) r.2

theorem Index.unique (a : Index B n z V X) (b : Index B n z V Y)
    (r : Regular B n z V) : FX.Mesh.congr B X Y := by
  intro i
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  apply r.2.mul_right_inj.mp
  fin_cases i
  · exact a.1.trans b.1.symm
  · exact a.2.1.trans b.2.1.symm
  exact a.2.2.trans b.2.2.symm

#print axioms Mark.cuts_iff
#print axioms Index.unique

end
end ThreeCubesResearch.LF

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A bicubic in A,B and p,q and two points on the associated
three-cube surface. The second point is integral on an Eisenstein
divisor condition, given here by r,s. -/
namespace ThreeCubesResearch.RaySufficiency.Bicubic

def F (x y z : ℤ) : ℤ := x^3+y^3+z^3
def L (A B p q : ℤ) : ℤ := q*A-p*B
def C (A B p q : ℤ) : ℤ := q*A+(q-p)*B
def T (A B p q : ℤ) : ℤ :=
  3*A^3*L A B p q+3*A^2*B*C A B p q-B^3*(p-q)*(2*A+B)
def U (A B p q : ℤ) : ℤ := -T A B p q
def V (A B p q : ℤ) : ℤ := T A B p q-3*A^3*L A B p q
def W (A B p q : ℤ) : ℤ := T A B p q-B^3*C A B p q
def N (A B p q : ℤ) : ℤ :=
  9*p*q*(A^3*q+A*B*(A+B)*(q-p))+B^3*(p^3-6*p^2*q+3*p*q^2+q^3)

set_option maxHeartbeats 1200000 in
theorem input (A B p q : ℤ) :
    F (U A B p q) (V A B p q) (W A B p q) = (A*B^2)^3*N A B p q := by
  unfold F U V W T L C N
  ring

theorem denominator {A B p q : ℤ}
    (ab : IsCoprime A B) (ap : IsCoprime A (p-q)) (bq : IsCoprime B (3*q)) :
    IsCoprime (A*B^2) (U A B p q) := by
  have ca : IsCoprime A (U A B p q) := by
    convert (ap.mul_right (ab.pow_right (n:=4))).add_mul_right_right
      (-3*A^2*L A B p q-3*A*B*C A B p q+2*B^3*(p-q)) using 1 <;> try rfl
    unfold U T
    ring
  have cb : IsCoprime B (U A B p q) := by
    convert (bq.mul_right (ab.symm.pow_right (n:=4))).neg_right.add_mul_right_right
      (3*A^3*p-3*A^2*C A B p q+B^2*(p-q)*(2*A+B)) using 1 <;> try rfl
    unfold U T L
    ring
  exact ca.mul_left cb.pow_left

theorem input_content {A B p q g : ℤ} (cp : IsCoprime p q)
    (cd : IsCoprime (A*B^2) (U A B p q))
    (hu : g ∣ U A B p q) (hv : g ∣ V A B p q) (hw : g ∣ W A B p q) :
    g ∣ 3 := by
  have cg := (cd.of_isCoprime_of_dvd_right hu).symm
  have ca := cg.of_mul_right_left
  have cb := cg.of_isCoprime_of_dvd_right
    (show B ∣ A*B^2 by exact ⟨A*B,by ring⟩)
  have hl : g ∣ 3*L A B p q := by
    apply (ca.pow_right (n:=3)).dvd_of_dvd_mul_left
    rw [show A^3*(3*L A B p q) = -(U A B p q+V A B p q) by unfold U V; ring]
    exact dvd_neg.mpr (dvd_add hu hv)
  have hc : g ∣ C A B p q := by
    apply (cb.pow_right (n:=3)).dvd_of_dvd_mul_left
    rw [show B^3*C A B p q = -(U A B p q+W A B p q) by unfold U W; ring]
    exact dvd_neg.mpr (dvd_add hu hw)
  have hq : g ∣ 3*q := by
    apply cb.dvd_of_dvd_mul_left
    rw [show B*(3*q) = 3*C A B p q-3*L A B p q by unfold C L; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hc _) hl
  have hp : g ∣ 3*p := by
    apply cb.dvd_of_dvd_mul_left
    rw [show B*(3*p) = 3*q*A-3*L A B p q by unfold L; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hq _) hl
  obtain ⟨i,j,hij⟩ := cp
  rw [show (3:ℤ)=i*(3*p)+j*(3*q) by linear_combination -3*hij]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)

def H (p q : ℤ) : ℤ := p^2-p*q+q^2
def A (p q r s : ℤ) : ℤ := r*(p-q)+s*q
def B (p q r s : ℤ) : ℤ := r*q-s*p
def X (p q r s : ℤ) : ℤ := r*(q^2-p^2)+s*q*(2*p-q)
def Y (p q r s : ℤ) : ℤ := s*p*(2*q-p)+r*q*(q-2*p)
def Z (p q r s : ℤ) : ℤ := (p+q)*A p q r s

section
variable (p q r s : ℤ)

theorem relation :
    C (A p q r s) (B p q r s) p q = s*H p q ∧
    p*A p q r s+q*B p q r s = r*H p q := by
  unfold A B C H
  constructor <;> ring

theorem target :
    F (X p q r s) (Y p q r s) (Z p q r s) = N (A p q r s) (B p q r s) p q := by
  unfold F X Y Z N A B
  ring

theorem transfer :
    let a := A p q r s
    let b := B p q r s
    F (U a b p q) (V a b p q) (W a b p q) =
      (a*b^2)^3*F (X p q r s) (Y p q r s) (Z p q r s) := by
  dsimp only
  rw [input, target]

theorem sum : X p q r s+Z p q r s = 3*s*p*q := by unfold X Z A; ring

end

#print axioms input
#print axioms denominator
#print axioms input_content
#print axioms transfer
end ThreeCubesResearch.RaySufficiency.Bicubic

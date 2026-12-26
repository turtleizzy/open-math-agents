import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! Inversion of a moving total-plane half at a prescribed incoming pair. -/

namespace ThreeCubesResearch.Dec26DescentChangingTotal

/-- Old pair difference and old total determine the new difference parameter H. -/
theorem elimination {z H s u w : ℚ}
    (hu : 2 * H * (1 + z ^ 2) = 4 * u + s * z * (z ^ 2 + 3))
    (hw : 8 * (w+s) = 3 * s * (1-z^2) + 4 * z * H) :
    8 * (z^2+1) * w = -s * (z^2+1)^2 + 8*u*z - 4*s := by
  linear_combination (z^2+1)*hw + 2*z*hu

/-- Cleared incoming coordinate equation for z=h/k and integer numerator sum S, difference U. -/
def fixedEquation (S U w h k : ℤ) : Prop :=
  24*k^2*(h^2+k^2)*w = -S*(h^2+k^2)^2 + 8*U*h*k^3 - 4*S*k^4

theorem finite_bounds {S U w h k : ℤ} (prim : IsCoprime h k) (eqn : fixedEquation S U w h k) :
    k^2 ∣ S ∧ (h^2+k^2) ∣ 16*(S^2+4*U^2) ∧
    (h^2+k^2) ∣ 4*(2*U*h-S*k) := by
  let L := h^2+k^2
  have cop : IsCoprime k L := by
    unfold L
    rw [pow_two k]
    exact (prim.symm.pow_right (n:=2)).add_mul_left_right k
  change 24*k^2*L*w = -S*L^2 + 8*U*h*k^3 - 4*S*k^4 at eqn
  have hk : k^2 ∣ S*L^2 := ⟨8*U*h*k-4*S*k^2-24*L*w,by linear_combination eqn⟩
  have hd : L ∣ 4*(2*U*h-S*k)*k^3 := ⟨S*L+24*k^2*w, by linear_combination -eqn⟩
  have hco : L ∣ 4*(2*U*h-S*k) := (cop.symm.pow_right (n:=3)).dvd_of_dvd_mul_right hd
  obtain ⟨H,hH⟩ := hco
  have hn : L ∣ 16*(S^2+4*U^2)*k^2 :=
    ⟨64*U^2 - 4*(2*U*h+S*k)*H, by
      dsimp [L] at hH ⊢
      linear_combination -4*(2*U*h+S*k)*hH⟩
  exact ⟨(cop.pow (m:=2) (n:=2)).dvd_of_dvd_mul_right hk,
    (cop.symm.pow_right (n:=2)).dvd_of_dvd_mul_right hn,⟨H,hH⟩⟩

theorem gaussian_factors {S U w h k : ℤ} (prim : IsCoprime h k) (hh : h ≠ 0)
    (eqn : fixedEquation S U w h k) :
    ∃ j H : ℤ, h*j-k*H=4*S ∧ h*H+k*j=8*U := by
  obtain ⟨H,hH⟩ := (finite_bounds prim eqn).2.2
  have hdiv : h ∣ k*(4*S+k*H) := ⟨8*U-h*H, by linear_combination -hH⟩
  obtain ⟨j,hj⟩ := prim.dvd_of_dvd_mul_left hdiv
  refine ⟨j,H,by linear_combination -hj,?_⟩
  apply mul_left_cancel₀ hh
  linear_combination -hH - k*hj

theorem quotient_identity {S U h k j H : ℤ} (hs : h*j-k*H=4*S) (hu : h*H+k*j=8*U) :
    j*(h^2+k^2) = 4*S*h+8*k*U := by
  linear_combination h*hs + k*hu

/-- The ratio z=1/3 (or its negative after swapping the old pair) realizes this integral return. -/
theorem prescribed_pair (c j : ℤ) :
    let A := 25*c+15*j
    let B := 2*c-15*j
    let w := 3*(j-c)
    let x := -8*c-9*j
    let y := 4*c+3*j
    let z := 10*c+9*j
    (A+B=27*c) ∧ (A-B=23*c+30*j) ∧
    A^3+B^3+(3*w)^3 = 27*(x^3+y^3+z^3) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem finite_379 : ∀ i : Fin 3035,
    ((((i.val : ℤ)^2+1) ∣ 9204688) → i.val ≤ 1) ∧
    ¬(((i.val : ℤ)^2+9) ∣ 9204688) := by decide

theorem no_half_equation_379 {w h k : ℤ} (prim : IsCoprime h k) (hk : 0<k) :
    ¬fixedEquation 27 379 w h k := by
  intro eqn
  obtain ⟨dK,dN,_⟩ := finite_bounds prim eqn
  norm_num at dN
  have hksq := Int.le_of_dvd (by decide : (0:ℤ)<27) dK
  have hk6 : k<6 := by
    by_contra! g
    nlinarith [sq_nonneg (k-6)]
  have hkset : k=1 ∨ k=3 := by interval_cases k <;> omega
  have hlen := Int.le_of_dvd (by decide : (0:ℤ)<9204688) dN
  have ha : h.natAbs < 3035 := by
    by_contra! g
    have gg : (3035 : ℤ) ≤ (h.natAbs : ℤ) := by exact_mod_cast g
    rw [Int.natCast_natAbs] at gg
    have sq := pow_le_pow_left₀ (by decide : (0:ℤ)≤3035) gg 2
    rw [sq_abs] at sq
    norm_num at sq
    nlinarith [sq_nonneg k]
  obtain ⟨small,impossible⟩ := finite_379 ⟨h.natAbs,ha⟩
  simp only [Int.natCast_natAbs, sq_abs] at small impossible
  rcases hkset with rfl|rfl
  · have hn : h.natAbs ≤ 1 := small (by simpa using dN)
    have hlen' : (h.natAbs : ℤ) ≤ 1 := by exact_mod_cast hn
    rw [Int.natCast_natAbs,abs_le] at hlen'
    obtain ⟨low,high⟩ := hlen'
    interval_cases h <;> norm_num [fixedEquation] at eqn <;> omega
  · exact impossible (by simpa using dN)

/-- The only possible nonzero integral cubes on the singular pencil satisfy this difference square. -/
theorem singular_equation {v U n : ℤ} (hn : 4*n=4*(3*v)^3 + 729+3*U^2)
    (he : 9*n=(3*v+9)^3) :
    U^2 = -(2*v-3)^2*(8*v+15) := by
  apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by decide)
  linear_combination 4*he - 9*hn

theorem soluble_surface_beyond_this_pencil :
    (203:ℤ)^3+(-176:ℤ)^3+(-144:ℤ)^3=27*(-2679) ∧
    (-2679:ℤ)=(-14:ℤ)^3+4^3+1^3 := by norm_num

end ThreeCubesResearch.Dec26DescentChangingTotal

#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.elimination
#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.finite_bounds
#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.gaussian_factors
#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.quotient_identity
#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.prescribed_pair

#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.no_half_equation_379
#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.singular_equation
#print axioms ThreeCubesResearch.Dec26DescentChangingTotal.soluble_surface_beyond_this_pencil

import Dec29AGIDensity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.GCongr

/-! Small-prime certificates for the positive Richmond chart. -/
namespace ThreeCubesResearch.ICN.Reciprocal
open ThreeCubesResearch.AGI.Density

set_option maxHeartbeats 1500000

private def j₂ (e r : ℤ) := e^3+6*e*r^2+2*r^3
private def m₂ (t e r : ℤ) := (t-j₂ e r)^2+9*t*(2*e+r)*r^2
private def a₂ (t e r : ℤ) := -243*t*e^3*r^3
private def b₂ (t e r : ℤ) :=
  2*(t-j₂ e r)^3-27*t*r^2*(-2*e*(t-j₂ e r)+r*j₂ e r)

private theorem parity (t e r : ℤ) (he : e ≡ 1 [ZMOD 2]) (hr : r ≡ 1 [ZMOD 2]) :
    m₂ t e r ≡ 1 [ZMOD 2] ∧ a₂ t e r ≡ b₂ t e r [ZMOD 2] := by
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℤ, t ≡ w [ZMOD 2] ∧ (w = 0 ∨ w = 1) :=
    ⟨t % 2,by simp [Int.ModEq],by omega⟩
  have hm : m₂ t e r ≡ m₂ w 1 1 [ZMOD 2] := by unfold m₂ j₂; gcongr
  have ha : a₂ t e r ≡ a₂ w 1 1 [ZMOD 2] := by unfold a₂; gcongr
  have hb : b₂ t e r ≡ b₂ w 1 1 [ZMOD 2] := by unfold b₂ j₂; gcongr
  rcases hw' with rfl|rfl <;>
    exact ⟨hm.trans (by decide +kernel), ha.trans (Int.ModEq.trans (by decide +kernel) hb.symm)⟩

theorem at_two (t e r : ℤ) (he : e ≡ 1 [ZMOD 2]) (hr : r ≡ 1 [ZMOD 2]) :
    M (8*t) (-2*e) r ≡ 64 [ZMOD 128] ∧ 512 ∣ X (8*t) (-2*e) r ∧
    512 ∣ Y (8*t) (-2*e) r ∧ 512 ∣ Z (8*t) (-2*e) r := by
  obtain ⟨hm,ha⟩ := parity t e r he hr
  have hm' : M (8*t) (-2*e) r = 64*m₂ t e r := by unfold M J m₂ j₂; ring
  have ha' : 972*(8*t)*(-2*e)^3*r^3 = 256*a₂ t e r := by unfold a₂; ring
  have hb' : T (8*t) (-2*e) r = 256*b₂ t e r := by unfold T J b₂ j₂; ring
  unfold X Y
  rw [hm',ha',hb']
  have hv := ha.dvd
  have hM : 64 * m₂ t e r ≡ 64 * 1 [ZMOD 64 * 2] := hm.mul_left'
  rw [mul_one] at hM
  refine ⟨hM,by omega,by omega,?_⟩
  refine ⟨-27*t*e*r^2*(t-e^3+3*e^2*r+6*e*r^2+r^3),?_⟩
  unfold Z L
  ring

theorem scaled_six (k : ℤ) :
    243 ∣ M (27*k) (-1) 2 - 81 ∧ 2187 ∣ T (27*k) (-1) 2 + 729 ∧
    729 ∣ Z (27*k) (-1) 2 := by
  unfold M T J Z L
  exact ⟨⟨3*k^2+46*k+208,by ring⟩, ⟨9*k^3-81*k^2-1725*k-5208,by ring⟩,
    ⟨-432*k^2-2736*k,by ring⟩⟩

theorem scaled_nine (k : ℤ) :
    243 ∣ M (9*k) (-1) 2 - 81*(k-25)^2 ∧ 729 ∣ T (9*k) (-1) 2 ∧
    729 ∣ Z (9*k) (-1) 2 := by
  unfold M T J Z L
  exact ⟨⟨32*k,by ring⟩, ⟨k^3-27*k^2-1725*k-15625,by ring⟩,
    ⟨-48*k^2-912*k,by ring⟩⟩

theorem scaled_unit (k s : ℤ) (hs : s=0 ∨ s=1) :
    81 ∣ M (9*k-1) (-1) (1+3*s) - 27*(s-k) ∧
    243 ∣ T (9*k-1) (-1) (1+3*s) ∧ 243 ∣ Z (9*k-1) (-1) (1+3*s) := by
  unfold M T J Z L
  rcases hs with rfl|rfl
  · exact ⟨⟨k^2+7*k+20,by ring⟩, ⟨3*k^3-6*k^2-140*k-268,by ring⟩,
      ⟨-36*k^2-140*k+16,by ring⟩⟩
  · exact ⟨⟨k^2+327*k+24473,by ring⟩, ⟨3*k^3-834*k^2-230108*k-11485784,by ring⟩,
      ⟨-576*k^2-58688*k+6528,by ring⟩⟩

theorem richmond_small5 : ∀ n : Fin 5,
    M (n.val : ℤ) (-1) 1 % 5 ≠ 0 ∨ M (n.val : ℤ) (-2) 1 % 5 ≠ 0 := by decide +kernel

theorem richmond_small7 : ∀ n : Fin 7,
    M (n.val : ℤ) (-1) 1 % 7 ≠ 0 ∨ M (n.val : ℤ) (-2) 1 % 7 ≠ 0 := by decide +kernel

theorem richmond_chamber :
    let t : ℚ := 21/4
    let s := 108/(t^2+72)
    let a := -(t^3+108*t-108)/(9*(t^2+72))
    let z := 6*(t+6)/(t^2+72)
    (s+a)/2 = 97/472 ∧ z-(s+a)/2 = 223/472 ∧ (s-a)/2-z = 95/472 ∧
    1/5 < (s+a)/2 ∧ 1/5 < z-(s+a)/2 ∧ 1/5 < (s-a)/2-z := by norm_num

#print axioms at_two
#print axioms scaled_six
#print axioms scaled_nine
#print axioms scaled_unit
#print axioms richmond_small5
#print axioms richmond_small7
#print axioms richmond_chamber
end ThreeCubesResearch.ICN.Reciprocal

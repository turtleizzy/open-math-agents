import Dec29FXNormScale

/-! Fourth-order contact near the equal direction in Dec29FXNormEqual. -/
namespace ThreeCubesResearch.FX.NormEqual
noncomputable section

def P (x y : ℝ) := (x^2-x*y+y^2)*(x+y)

def A (a s : ℝ) := a^3-9*a*s^2
def B (a s : ℝ) := 3*a^2*s-3*s^3

/-- Multiplication of 1+ω by the cube of a+(1+2ω)s.
The coordinates are computed in the basis 1,ω. -/
theorem direction (a s : ℝ) :
    let p := (a+s)^3-3*(a+s)*(2*s)^2+(2*s)^3
    let q := 3*(a+s)^2*(2*s)-3*(a+s)*(2*s)^2
    p-q = A a s-B a s ∧ p = A a s+B a s := by
  unfold A B
  constructor <;> ring

theorem contact {d : ℝ} (hd : 2*d^3=1) (a s : ℝ) :
    P (d*(A a s-B a s)) (d*(A a s+B a s)) =
      a^9-54*a^5*s^4-216*a^3*s^6-243*a*s^8 := by
  unfold A B P
  linear_combination (a^9-54*a^5*s^4-216*a^3*s^6-243*a*s^8)*hd

private theorem increment {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1+9*u ≤ (1+u)^9 ∧ (1+u)^9 ≤ 1+511*u := by
  have h0 : 1 ≤ 1+u := by linarith
  have h1 : 1+u ≤ 2 := by linarith
  have h (j : ℕ) : 1 ≤ (1+u)^j ∧ (1+u)^j ≤ 2^j :=
    ⟨one_le_pow₀ h0,pow_le_pow_left₀ (by positivity) h1 _⟩
  let a := 1+u
  let S := 1+a+a^2+a^3+a^4+a^5+a^6+a^7+a^8
  have k : 9 ≤ S ∧ S ≤ 511 := by
    unfold S a
    constructor <;> linarith only [h0,h1,h 2,h 3,h 4,h 5,h 6,h 7,h 8]
  have e : (1+u)^9=1+S*u := by unfold S a;ring
  rw [e]
  exact ⟨by gcongr;exact k.1,by gcongr;exact k.2⟩

theorem displaced {d u s : ℝ} (hd : 2*d^3=1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hs : |s| ≤ 1) (fit : 1000*s^4 ≤ u) :
    let x := d*(A (1+u) s-B (1+u) s)
    let y := d*(A (1+u) s+B (1+u) s)
    1+5*u ≤ P x y ∧ P x y ≤ 1+511*u := by
  dsimp only
  rw [contact hd]
  have p : 1+u ≤ 2 := by linarith
  have h6 : s^6 ≤ s^4 := by
    simpa only [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ s^6),
      abs_of_nonneg (by positivity : 0 ≤ s^4)] using
      pow_le_pow_of_le_one (abs_nonneg s) hs (show 4 ≤ 6 by decide)
  have h8 : s^8 ≤ s^4 := by
    simpa only [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ s^8),
      abs_of_nonneg (by positivity : 0 ≤ s^4)] using
      pow_le_pow_of_le_one (abs_nonneg s) hs (show 4 ≤ 8 by decide)
  have q : 54*(1+u)^5*s^4 ≤ 54*2^5*s^4 := by gcongr
  have r : 216*(1+u)^3*s^6 ≤ 216*2^3*s^4 := by gcongr
  have w : 243*(1+u)*s^8 ≤ 243*2*s^4 := by gcongr
  constructor
  · linarith only [q,r,w,fit,increment hu hu',show 0 ≤ s^4 by positivity]
  · exact le_trans (sub_le_self _ (by positivity))
      (le_trans (sub_le_self _ (by positivity))
        (le_trans (sub_le_self _ (by positivity)) (increment hu hu').2))

#print axioms direction
#print axioms contact
#print axioms displaced
end
end ThreeCubesResearch.FX.NormEqual

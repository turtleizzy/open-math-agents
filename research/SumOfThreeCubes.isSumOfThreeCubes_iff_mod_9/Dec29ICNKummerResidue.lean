import Dec29ICNKummerSeed

/-! An integral model of the first two coordinates at the marked point,
and the local cancellation at two and three. -/

namespace ThreeCubesResearch.ICN.Kummer

variable {K : Type*} [CommRing K]

def U (b c : K) := 9*b^3*c^3*(b^3+c^3)
def V (b c : K) := (b^3-c^3)*(2*b^3+c^3)*(b^3+2*c^3)
def W (b c : K) := 6*b*c*(b^6+b^3*c^3+c^6)

theorem ratios (b c : ℚ) (hb : b ≠ 0) (hc : c ≠ 0) :
    let a := 3*b^2*c^2*(b^3+c^3)/H b c
    let d := (b^3-c^3)*(2*b^3+c^3)*(b^3+2*c^3)/(3*b*c*H b c)
    (a+d)/2=(U b c+V b c)/W b c ∧ (a-d)/2=(U b c-V b c)/W b c := by
  have h := seed_nonzero b c hb
  dsimp only
  unfold U V W
  rw [show b^6+b^3*c^3+c^6=H b c by rfl]
  constructor <;> field_simp <;> ring

theorem at_two : ∀ b c : ZMod 4, 2*b=2 → 2*c=2 →
    W b c=2 ∧ 2*U b c=0 ∧ 2*V b c=0 := by decide +kernel

theorem at_three_num : ∀ b c : ZMod 9, 3*b=3*c → 3*b≠0 →
    b^6+b^3*c^3+c^6=3 ∧ U b c=0 ∧ V b c=0 := by decide +kernel

theorem marked_cubes (b c : K) :
    (U b c+V b c)^3+(U b c-V b c)^3=(b^3+c^3)*(W b c)^3 := by
  unfold U V W
  ring

#print axioms ratios
#print axioms at_two
#print axioms at_three_num
#print axioms marked_cubes
end ThreeCubesResearch.ICN.Kummer

import Dec28SpinTower

/-! A second order Taylor lift for an integral cubic expression. -/
namespace ThreeCubesResearch.CubeFactor

def H (a : ℤ) : ℤ := 8*a^4-60*a^3+258*a^2-557*a+729
def P (a : ℤ) : ℤ := 2*a^2-7*a+14

theorem inverse_cube (a : ℤ) :
    729-a*P a^3 = (1-a)^3*H a := by
  unfold H P
  ring

def slope (a : ℤ) : ℤ := 32*a^3-180*a^2+516*a-557
def curve (a : ℤ) : ℤ := 48*a^2-180*a+258

theorem raise_order (a r b c : ℤ)
    (e : H a = 729*r)
    (f : r^2 ∣ 729+slope a*b+(slope a*c+curve a*b^2)*r) :
    r^3 ∣ H (a+r*(b+r*c)) := by
  obtain ⟨k,hk⟩ := f
  refine ⟨k+curve a*c*(2*b+r*c)+(32*a-60+8*r*(b+r*c))*(b+r*c)^3,?_⟩
  unfold H slope curve at *
  linear_combination e + r*hk

theorem H_congr {s a b : ℤ} (e : a ≡ b [ZMOD s]) : H a ≡ H b [ZMOD s] := by
  exact (((((e.pow 4).mul_left 8).sub ((e.pow 3).mul_left 60)).add
    ((e.pow 2).mul_left 258)).sub (e.mul_left 557)).add (Int.ModEq.refl _)

theorem substitute (a r u v w b c : ℤ)
    (e : H a = 729*r)
    (f : r^2 ∣ 729+slope a*b+(slope a*c+curve a*b^2)*r)
    (ea : a=14112^3*u)
    (eb : b=3*u*14112^2*v)
    (ec : c=3*u*14112*(v^2+14112*w)) :
    r^3 ∣ H (u*(14112+v*r+w*r^2)^3) := by
  have he : u*(14112+v*r+w*r^2)^3 ≡ a+r*(b+r*c) [ZMOD r^3] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-u*((v+w*r)^3+3*14112*w*(2*v+r*w)),?_⟩
    rw [ea,eb,ec]
    ring
  exact (H_congr he).symm.dvd_iff.mp (raise_order a r b c e f)

end ThreeCubesResearch.CubeFactor

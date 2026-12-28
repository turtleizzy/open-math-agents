import Dec27IDSplitIdentity

/-! A norm identity on the common radial plane of the three rotated inputs. -/
namespace ThreeCubesResearch.ID.SplitForm

variable {n X Y A E s z : ℤ}

def K (X Y : ℤ) := X^2-X*Y+Y^2
def F (A E s z t : ℤ) :=
  (s*E^3-9*A^2*E*(s-3*z))^2+27*A^2*((s+9*t)*A^2+2*s*E^2)^2

theorem eisenstein (n X Y : ℤ) :
    4*n^2*K X Y^3=(n*(X+Y)*g X Y)^2+27*(n*X*Y*(X-Y))^2 := by
  unfold K g
  ring

theorem polar (hE : E≠0) (hz : s*Z n X Y A E=S A E*z) :
    s*n*(X+Y)*g X Y= -2*(s*E^3-9*A^2*E*(s-3*z)) := by
  unfold Z S at hz
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (-2:ℤ)≠0) hE)
  linear_combination hz

theorem secondary (hE : E≠0) (hz : s*Z n X Y A E=S A E*z)
    (hc : C n X Y A E=0 ∨ L n X Y A E=0) :
    ∃ t : ℤ, s*n*X*Y*(X-Y)= -2*A*((s+9*t)*A^2+2*s*E^2) := by
  rcases hc with hc|hc
  · refine ⟨0,?_⟩
    unfold C at hc
    linear_combination s*hc
  refine ⟨2*s+4*z,?_⟩
  have he := polar hE hz
  unfold L at hc
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) hE)
  linear_combination 4*A*he-s*hc

theorem invariant (hE : E≠0) (hz : s*Z n X Y A E=S A E*z)
    (hc : C n X Y A E=0 ∨ L n X Y A E=0) :
    ∃ t : ℤ, n^2*K X Y^3*s^2=F A E s z t := by
  obtain ⟨t,h⟩ := secondary hE hz hc
  have hp := polar hE hz
  refine ⟨t,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  have he : 4*(n^2*K X Y^3*s^2)=(s*n*(X+Y)*g X Y)^2+27*(s*n*X*Y*(X-Y))^2 := by
    linear_combination s^2*eisenstein n X Y
  rw [he,hp,h]
  unfold F
  ring

#print axioms invariant

end ThreeCubesResearch.ID.SplitForm

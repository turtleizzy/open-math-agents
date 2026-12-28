import Dec27IDGeneralMultiplier

/-! Both the exact cube equality and primitivity hold after the affine shift. -/
namespace ThreeCubesResearch.ID.Translate

variable {c a G B D r v K J s h : ℤ}

def first (a B D K : ℤ) := 3*K*B+(K-27*B^3)*X a B D
def lateral (c a B D K h L : ℤ) := 3*K*(4*c^2*B)+h*(Y a B D+L)

theorem Frame.integral (f : Frame c a G B D r v K) (hh : K-2*c*h=27*B^3) :
    first a B D K ^3+lateral c a B D K h (Z G r) ^3+
      lateral c a B D K h (-Z G r) ^3=G*K^4 := by
  have e : G*K*(K-2*c*h)=27*K*(G*B^3) := by rw [hh];ring
  have h₁ : first a B D K=3*K*B+h*(2*c*X a B D) := by
    unfold first
    linear_combination X a B D*hh
  rw [h₁,lateral,lateral,←sub_eq_add_neg,f.jet.transfer e]
  ring

theorem Frame.linear (f : Frame c a G B D r v K) (hh : K-2*c*h=27*B^3) :
    first a B D K+16*a*c*(lateral c a B D K h (Z G r)+lateral c a B D K h (-Z G r))=
      G*B*(4*K-27*B^3) := by
  calc
    _ = 3*K*B*(1+128*a*c^3)+(K-27*B^3)*(X a B D+16*a*Y a B D) := by
      unfold first lateral
      linear_combination -(16*a*Y a B D)*hh
    _ = _ := by rw [f.sum,← f.cube,show 128*a*a=128*a^2 by ring,←f.level];ring

theorem Frame.first_factor (f : Frame c a G B D r v K) :
    4*a*first a B D K= -(4*a*K*B)+G*((5+16*a)*B*(2*B^2+B*D-D^2-D^3)
      -10*B^4-64*a^2*(K-27*B^3)) := by
  have he : X a B D=(1+16*a)*B-16*a*G := by rw [←f.plus,X];ring
  rw [first,he]
  linear_combination (5+16*a)*B*f.combo + 10*B^4*f.level

theorem Seed.firstG (f : Seed c a G B D r v K J s) :
    IsCoprime G (first a B D K) := by
  have hc : IsCoprime G (-(4*a*K*B)) :=
    ((f.ground.mul_right f.levelK).mul_right f.baseG).neg_right
  have h : IsCoprime G (4*a*first a B D K) := by
    rw [f.toFrame.first_factor]
    exact hc.add_mul_left_right _
  exact h.of_mul_right_right

theorem Seed.primitive (f : Seed c a G B D r v K J s) (hh : K-2*c*h=27*B^3) :
    Affine.Primitive (first a B D K) (lateral c a B D K h (Z G r))
      (lateral c a B D K h (-Z G r)) := by
  have h₂₇ : IsCoprime K 27 := f.thirdK.symm.pow_right (n:=3)
  have he : IsCoprime K (4*K-27*B^3) := by
    rw [show 4*K-27*B^3= -(27*B^3)+K*4 by ring]
    exact (h₂₇.mul_right f.baseK.symm.pow_right).neg_right.add_mul_left_right _
  have hf : IsCoprime K (G*B*(4*K-27*B^3)) :=
    (f.levelK.symm.mul_right f.baseK.symm).mul_right he
  intro g hx hy hz
  have hc₁ : IsCoprime G g := f.firstG.of_isCoprime_of_dvd_right hx
  have hc₂ : IsCoprime K g := by
    apply hf.of_isCoprime_of_dvd_right
    rw [←f.toFrame.linear hh]
    exact dvd_add hx (dvd_mul_of_dvd_right (dvd_add hy hz) _)
  have hc : IsCoprime (G*K^4) g := hc₁.mul_left hc₂.pow_left
  have hd : g ∣ G*K^4 := by
    rw [←f.toFrame.integral hh]
    exact dvd_add (dvd_add (dvd_pow hx (by decide)) (dvd_pow hy (by decide))) (dvd_pow hz (by decide))
  exact hc.symm.isUnit_of_dvd hd |>.dvd

#print axioms Frame.integral
#print axioms Frame.linear
#print axioms Seed.firstG
#print axioms Seed.primitive

end ThreeCubesResearch.ID.Translate

import Dec30NXGUnit

/-! The Pell transformation translates one coordinate modulo nine and rescales both by a cube at the level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Rotation

def Form (t f g : ℤ) := w t^3*K t*f^2+27*g^2-27*K t^2*f*g

def X (t f g : ℤ) := -a t*f-27*b t*g
def Y (t f g : ℤ) := w t^3*K t*b t*f-d t*g

variable {t f g : ℤ}

theorem seed (t : ℤ) : Form t 1 t=w t := by
  unfold Form K w
  ring

theorem preserve (t f g : ℤ) : Form t (X t f g) (Y t f g)=Form t f g := by
  calc
    _=(a t*d t+27*w t^3*K t*b t^2)*Form t f g := by unfold X Y Form d; ring
    _=_ := by rw [unit,one_mul]

theorem shift (h : 9 ∣ f-1) (g : ℤ) :
    9 ∣ X t f g-1 ∧ 9 ∣ Y t f g-(g-b t) := by
  have i : 1 ≡ f [ZMOD 9] := Int.modEq_iff_dvd.mpr h
  have j : w t ≡ -1 [ZMOD 9] := by unfold w Int.ModEq;omega
  have k : K t ≡ 1 [ZMOD 9] := by unfold K Int.ModEq;omega
  have l : a t ≡ -1 [ZMOD 9] := by unfold a Int.ModEq;omega
  have m : d t ≡ -1 [ZMOD 9] := by
    unfold d
    rw [mul_assoc]
    unfold a Int.ModEq
    omega
  have r : 27 ≡ 0 [ZMOD 9] := by decide
  constructor
  · unfold X
    have p := (l.neg.mul i.symm).sub ((r.mul_right (b t)).mul_right g)
    norm_num at p
    rw [neg_mul]
    exact Int.modEq_iff_dvd.mp p.symm
  have p := ((((j.pow 3).mul k).mul_right (b t)).mul i.symm).sub (m.mul_right g)
  unfold Y
  apply Int.modEq_iff_dvd.mp
  apply Int.ModEq.symm
  exact p.trans (by rw [show (-1:ℤ)^3*1*b t*1-(-1)*g=g-b t by ring])

theorem at_w (h : w t ∣ 9*g-f) :
    w t ∣ 9*Y t f g-X t f g ∧ w t ∣ X t f g-27*f := by
  obtain ⟨u,hu⟩ := h
  have k : w t ∣ d t-a t-3*b t := by
    refine ⟨3*(w t-1)*(3*K t+1)*b t,?_⟩
    unfold d
    linear_combination 3*(3*K t+1)*b t*(threeK t)
  obtain ⟨v,hv⟩ := k
  obtain ⟨m,hm⟩ := reduction t
  constructor
  · refine ⟨9*w t^2*K t*b t*f-d t*u+3*b t*u-v*f,?_⟩
    unfold X Y
    linear_combination -(d t-3*b t)*hu-f*hv
  refine ⟨-3*b t*u+v*f-m*f,?_⟩
  unfold X
  linear_combination -3*b t*hu+f*hv-f*hm

#print axioms preserve
#print axioms shift
#print axioms at_w
end Toric.Rotation

end ThreeCubesResearch.NX

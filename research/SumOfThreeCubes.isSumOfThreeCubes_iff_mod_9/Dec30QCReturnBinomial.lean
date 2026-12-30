import Dec30QCReturnFifth

/-! A seventh power combines a sixth-power and a square relation with coefficients of controlled height. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

def tail (x y : ℤ) := 21*x^5+35*x^4*y+35*x^3*y^2+21*x^2*y^3+7*x*y^4+y^5

theorem Bnd.tail (h : Bnd α 20 5 x) (g : Bnd α 20 5 y) :
    Bnd α 106 25 (Return.tail x y) := by
  have a := Bnd.base α (show |(21:ℤ)| ≤ 1000 by decide)
  have b := Bnd.base α (show |(35:ℤ)| ≤ 1000 by decide)
  have c := Bnd.base α (show |(7:ℤ)| ≤ 1000 by decide)
  have q := (a.mul (h.pow 5)).add ((b.mul (h.pow 4)).mul g)
  have r := q.add ((b.mul (h.pow 3)).mul (g.pow 2))
  have v := r.add ((a.mul (h.pow 2)).mul (g.pow 3))
  exact (v.add ((c.mul h).mul (g.pow 4))).add (g.pow 5)

theorem seventh (h : Bnd α 20 5 x) (g : Bnd α 20 5 y)
    (e : Link α 139 27 (t*x^6)) (f : Link α 63 7 (t*y^2)) :
    Link α 170 32 (t*(x+y)^7) := by
  have b : Bnd α 22 5 (x+7*y) := h.add ((Bnd.base α (by decide : |(7:ℤ)| ≤ 1000)).mul g)
  rw [show t*(x+y)^7=t*x^6*(x+7*y)+t*y^2*tail x y by unfold tail;ring]
  exact (e.mul b).add (f.mul (h.tail g))

theorem Combo.seventh (h : Combo α a F 16 2 x) (a0 : Bnd α 3 2 a) (f0 : Bnd α 2 3 F)
    (e : Link α 43 9 (t*a^6)) (f : Link α 31 3 (t*F^2)) :
    Link α 170 32 (t*x^7) := by
  obtain ⟨y,z,c,d,rfl⟩ := h
  apply Return.seventh ((c.mul a0).mono (by decide)) ((d.mul f0).mono (by decide))
  · rw [show t*(y*a)^6=t*a^6*y^6 by ring]
    exact e.mul (c.pow 6)
  · rw [show t*(z*F)^2=t*F^2*z^2 by ring]
    exact f.mul (d.pow 2)

#print axioms Combo.seventh

end
end Return

end ThreeCubesResearch.QC

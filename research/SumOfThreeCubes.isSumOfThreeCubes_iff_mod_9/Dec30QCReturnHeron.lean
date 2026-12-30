import Dec30QCReturnMoments

/-! A Heron identity transfers the bound on three differences to a sixth power times a fixed nonzero discriminant. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

def heron (Y : Vec) := (Y 0+Y 1+Y 2)^2-2*(Y 0^2+Y 1^2+Y 2^2)

def disc (A : Vec) := (A 0+A 1+A 2)*(A 0+A 1-A 2)*(A 0-A 1+A 2)*(-A 0+A 1+A 2)

theorem heron_eval (a : ℤ) (y : Vec) :
    heron (fun i => a*(y i)^2)=a^2*disc y := by unfold heron disc;ring

theorem Link.square (e : Link α i 2 (x-y)) (f : Bnd α j 6 x) (g : Bnd α j 6 y) :
    Link α (i+(max j j+1)) 8 (x^2-y^2) := by
  rw [sq_sub_sq]
  exact e.left (f.add g)

theorem heron_compare (e : ∀ i, Link α 9 2 (A i-P i)) (f : ∀ i, Bnd α 16 6 (A i))
    (g : ∀ i, Bnd α 16 6 (P i)) : Link α 31 8 (heron A-heron P) := by
  have m : Link α 11 2 (A 0+A 1+A 2-(P 0+P 1+P 2)) := by
    convert ((e 0).add (e 1)).add (e 2) using 1 <;> try rfl
    ring
  have z := m.square (((f 0).add (f 1)).add (f 2)) (((g 0).add (g 1)).add (g 2))
  have w (i : Fin 3) := (e i).square (f i) (g i)
  have d := (((w 0).add (w 1)).add (w 2)).left (Bnd.base α (show |(2:ℤ)| ≤ 1000 by decide))
  convert z.sub d using 1 <;> try rfl
  unfold heron
  ring

def cubes (A : Vec) : Vec := fun i => A i^3

theorem Cone.sixth (h : Cone α A v) : Link α 31 8 (9*polar A v^6*disc (cubes A)) := by
  have u := heron_compare h.compare h.weighted h.fixed
  let q : Vec := fun i => A i^2*v i
  have e : disc q=0 := by
    have z : q 0+q 1+q 2=0 := by
      have d := h.tangent
      unfold polar at d
      unfold q
      linear_combination d
    simp [disc,z]
  have z : heron (Return.weighted A v)=0 :=
    (heron_eval (3*polar A v^2*cube A) q).trans (by rw [e,mul_zero])
  have b : heron (Return.fixed A v)=9*polar A v^6*disc (cubes A) :=
    (heron_eval (3*polar A v^3) (cubes A)).trans (by ring)
  rw [z,b,zero_sub] at u
  simpa only [neg_neg] using u.neg

#print axioms heron_compare
#print axioms Cone.sixth

end
end Return

end ThreeCubesResearch.QC

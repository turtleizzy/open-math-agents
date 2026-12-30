import Dec30QCReturnFit

/-! Height bounds for the vector operations in the two rational recovery arguments. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Box (p h : ℕ) (A : Vec) := ∀ i, Fit p h (A i)

theorem Box.of_size (hp : p.Prime) (h : sz A ≤ (p:ℤ)^i) : Box p i A :=
  fun j => ⟨hp,(coord A j).trans h⟩

theorem Box.size (h : Box p i A) : sz A ≤ (p:ℤ)^i := FX.Mesh.bound (fun j => (h j).le)

theorem Box.mono (h : Box p i A) (e : i ≤ j) : Box p j A := fun k => (h k).mono e

theorem Box.cube (h : Box p i A) : Fit p (3*i+2) (cube A) :=
  ((((h 0).pow 3).add ((h 1).pow 3)).add ((h 2).pow 3)).mono (by omega)

theorem Box.polar (h : Box p i A) (e : Box p j P) : Fit p (i+2*j+2) (polar A P) :=
  ((((h 0).mul ((e 0).pow 2)).add ((h 1).mul ((e 1).pow 2))).add
    ((h 2).mul ((e 2).pow 2))).mono (by omega)

theorem Box.dot (h : Box p i A) (e : Box p j P) : Fit p (i+j+2) (dot A P) :=
  ((((h 0).mul (e 0)).add ((h 1).mul (e 1))).add ((h 2).mul (e 2))).mono (by omega)

theorem Box.cross (h : Box p i A) (e : Box p j P) : Box p (i+j+1) (cross A P) := by
  intro r
  have g (s t : Fin 3) := (((h s).mul (e t)).sub ((h t).mul (e s))).mono
    (show max (i+j) (i+j)+1 ≤ i+j+1 by omega)
  fin_cases r
  · exact g 1 2
  · exact g 2 0
  · exact g 0 1

theorem Box.grad (h : Box p i A) : Box p (i*2) (Grad A) := fun k => (h k).pow 2
theorem Box.scale (h : Box p i A) (e : Fit p j x) : Box p (j+i) (x • A) := fun k => e.mul (h k)
theorem Box.add (h : Box p i A) (e : Box p j P) : Box p (max i j+1) (A+P) := fun k => (h k).add (e k)
theorem Box.sub (h : Box p i A) (e : Box p j P) : Box p (max i j+1) (A-P) := fun k => (h k).sub (e k)

theorem Box.cancel (h : Box p i A) (v : A=x • P) (e : x ≠ 0) : Box p i P := by
  intro j
  apply (h j).reduce
  rw [v,Pi.smul_apply,smul_eq_mul,abs_mul]
  have u := abs_pos.mpr e
  exact le_mul_of_one_le_left (abs_nonneg _) (by omega)

#print axioms Box.polar
#print axioms Box.cross
#print axioms Box.cancel

end
end Return

end ThreeCubesResearch.QC

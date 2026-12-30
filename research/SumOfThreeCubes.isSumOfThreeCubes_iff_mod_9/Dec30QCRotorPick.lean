import Dec30QCRotorAnchor

/-! The projected gradient transfers the small linear combination between compatible lifts. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


variable {t x y l : ℤ}

def proj (A U : Vec) (t x y : ℤ) : Vec :=
  ![0,x,y]+(t*U 0^2) • Grad A

structure Pick (A U : Vec) (B : ℕ) (t x y : ℤ) : Prop where
  left : (B:ℤ) ∣ x-t*slope A U 1
  right : (B:ℤ) ∣ y-t*slope A U 2

theorem Pick.along (h : Pick A U B t x y) (i : Fin 3) :
    (B:ℤ) ∣ proj A U t x y i - (t*A 0^2)*U i^2 := by
  fin_cases i
  · simp [proj,Grad]
    ring_nf
    simp
  · convert h.left using 1
    simp [proj,Grad,RootBarrier.slope]
    ring
  · convert h.right using 1
    simp [proj,Grad,RootBarrier.slope]
    ring

theorem Pick.shift (h : Pick A U B t x y) (a : Anchor n D A U B F)
    (c : ∀ i, (B:ℤ) ∣ Z i-U i) (e : (B:ℤ)^2 ∣ cube Z-n) :
    (B:ℤ)^2 ∣ Cost D A x y U-Cost D A x y Z-(t*U 0^2)*Plane D A Z := by
  have d := Seven.dot_diff ⟨t*A 0^2,h.along⟩ c a.precise e
  have j := a.plane
  have eq : Cost D A x y U-Cost D A x y Z-(t*U 0^2)*Plane D A Z =
      -D*(3*(dot (proj A U t x y) U-dot (proj A U t x y) Z)) := by
    simp only [proj,Cost,Plane,dot,Grad,polar,Pi.sub_apply,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at j ⊢
    simp
    linear_combination -3*t*U 0^2*j
  rw [eq]
  exact dvd_mul_of_dvd_right d _

theorem Pick.kill (h : Pick A U B t x y) (a : Anchor n D A U B F)
    (d : (B:ℤ) ∣ l*Cost D A x y U) :
    (B:ℤ) ∣ (3*l*t*A 0^2)*polar (A-D • U) U := by
  let W := A-D • U
  have j : polar W A = 0 := a.plane
  have q : (B:ℤ) ∣ dot W (proj A U t x y-(t*A 0^2) • Grad U) :=
    Seven.dot_dvd W h.along
  have e : (3*l*t*A 0^2)*polar W U =
      l*Cost D A x y U-3*l*dot W (proj A U t x y-(t*A 0^2) • Grad U) := by
    simp only [W,proj,Cost,dot,Grad,polar,Pi.sub_apply,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at j ⊢
    simp
    linear_combination 3*l*t*U 0^2*j
  rw [show A-D • U = W from rfl,e]
  exact dvd_sub d (dvd_mul_of_dvd_right q _)

#print axioms Pick.shift
#print axioms Pick.kill

end
end Rotor

end ThreeCubesResearch.QC

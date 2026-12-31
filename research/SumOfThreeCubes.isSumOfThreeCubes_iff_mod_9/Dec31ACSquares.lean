import Dec31ACSystem

/-! Rank one gives the squared coordinates by projecting an arbitrary sample. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

def basis (i : Fin 3) : Vec := fun j => if j = i then 1 else 0

theorem basis_dot (i : Fin 3) (B : Vec) : dot (basis i) B = B i := by
  fin_cases i <;> simp [dot,basis]

theorem basis_polar (i : Fin 3) (X : Vec) : polar (basis i) X = X i ^ 2 := by
  fin_cases i <;> simp [polar,basis]

theorem Fit.squares (f : Fit n P m X) (r : P A a)
    (e : ∀ B b, P B b → cross A B = 0) : Sample m n a (n • A) X := by
  refine ⟨f.level,fun i => ?_⟩
  let V := A i • X - dot A X • basis i
  have t : (m:ℤ) ∣ polar V X := by
    apply f.normal
    intro B b l
    rw [show dot V B = A i * dot X B - dot A X * dot (basis i) B by
          simp [V,dot];ring,basis_dot]
    unfold dot
    linear_combination X 0*cross_coord (e B b l) i 0+
      X 1*cross_coord (e B b l) i 1+X 2*cross_coord (e B b l) i 2
  have d : polar V X = A i * cube X - dot A X * X i ^ 2 := by
    rw [show polar V X = A i * cube X - dot A X * polar (basis i) X by
          simp [V,polar,cube];ring,basis_polar]
  rw [Pi.smul_apply,smul_eq_mul,
    show n*A i - a*X i^2 = polar V X - A i*(cube X-n) + (dot A X-a)*X i^2 by
      rw [d];ring]
  exact dvd_add (dvd_sub t (dvd_mul_of_dvd_right f.level _))
    (dvd_mul_of_dvd_left (f.row A a r) _)

theorem Large.den (h : Large R n P) (hn : ¬ Represented n) (r : P A a)
    (z : A ≠ 0) (e : ∀ B b, P B b → cross A B = 0) : a ≠ 0 := by
  obtain ⟨i,l⟩ := exists_coord z
  intro y
  apply mul_ne_zero (nz_of_absent hn) l
  apply h.force (h.level.mul (h.normal A a r i)) (by decide)
  intro m X hX
  simpa only [Pi.smul_apply,smul_eq_mul,y,zero_mul,sub_zero] using (hX.squares r e).squares i

#print axioms Fit.squares
#print axioms Large.den

end
end ThreeCubesResearch.AC

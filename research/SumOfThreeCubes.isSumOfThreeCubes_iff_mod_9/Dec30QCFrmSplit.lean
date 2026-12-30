import Dec30QCFrmMirror

/-! Fill the missing factor using one real lattice on each side of the reflection. -/
namespace ThreeCubesResearch.QC

namespace Frm

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox Piv

variable {n k c r y z s : ℤ} {d q : Eis} {A B : Vec ℤ} {E G H : Vec Eis}


variable {a : ℤ} {P D : Vec ℤ}

theorem nonzero (hn : ¬∃ i : ℤ, i^3=n) (he : form 1 r y z=n) : y+z ≠ 0 := by
  intro v
  rw [show y= -z by omega] at he
  exact hn ⟨r,by unfold form at he; linear_combination he⟩

theorem split (hn : ¬∃ i : ℤ, i^3=n) (he : form 1 r y z=n)
    (f : Proj.Factor n c r y z A B) (g : Proj.Factor n a (-r) y (z-r) P D) :
    ∃ E, mul (n:Eis) E (conj (turn P))=sc (a:Eis) (Proj.rotated n A B) := by
  have hc : c ≠ 0 := by have := f.hc.1; omega
  have t₁ := f.rotated_eq
  rw [←apex₃] at t₁
  have u : W*(-r:Eis)+apex r y z ≠ 0 := by
    rw [apex₁]
    exact Int.cast_ne_zero.mpr (nonzero hn he)
  have v : star W*r+apex r y z ≠ 0 := by
    rw [apex₂]
    exact Int.cast_ne_zero.mpr (nonzero hn ((mirror r y z).trans he))
  have m : N (n:Eis) (turn A)=(c:Eis)*(W*(-r:Eis)+apex r y z) := by
    rw [apex₁,norm_turn,f.norm,Int.cast_mul]
  have p : N (n:Eis) (conj (turn P))=(a:Eis)*(star W*r+apex r y z) := by
    rw [apex₂,reverse_norm,g.norm,Int.cast_mul]
  have b : W*(-r:Eis)+apex r y z ∣ ev (star W*r) (turn A) := by
    rw [apex₁,ev_turn]
    exact map_dvd (Int.castRingHom Eis) f.eval
  have e : star W*r+apex r y z ∣ ev (W*(-r:Eis)) (conj (turn P)) := by
    rw [apex₂,reverse_eval]
    exact map_dvd (Int.castRingHom Eis) g.eval
  obtain ⟨E,h⟩ := Piv.fill (residual he) u v (Int.cast_ne_zero.mpr hc) m p b e t₁
  exact ⟨E,(NormGrid.mul_comm ..).trans h⟩

theorem plane_cube (he : form 1 r y z=n) :
    (star W*r+y+z)^3-(n:Eis)=
      3*((y+z:ℤ):Eis)*((y+(z-r):ℤ):Eis)*star W*beta r z := by
  rw [←he]
  simp only [form,norm_formula,beta]
  apply QuadraticAlgebra.ext <;> simp [W,pow_succ,re_mul,im_mul,star_mk] <;> ring

#print axioms split
#print axioms plane_cube

end Frm

end ThreeCubesResearch.QC

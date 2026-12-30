import Dec30QCPivLattice
import Dec30QCPivCross
import Dec30QCPivScalar

/-! A lift for each integer deformation at a fixed noncube level. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


theorem turn_form (he : form k r y z=n) :
    (star W*r)^3+(y:Eis)^3+(z:Eis)^3-n=
      (y+z:Eis)*(star W*r+z)*(3*k*W*star (beta r z)) := by
  have a : ((r:ℤ):Eis)^3+(y:Eis)^3+(z:Eis)^3-3*k*(y+z)*(beta r z).norm=n := by
    unfold form at he
    exact_mod_cast he
  rw [NormGrid.norm_eis] at a
  rw [beta_scaled r z] at a
  rw [mul_pow,Z3,beta_scaled r z]
  linear_combination a

theorem combine (hr : r ≠ 0) (hs : y+z ≠ 0) (he : form k r y z=n)
    (f : Proj.Factor n c r y z A B) (e : N (n:Eis) E=q*beta r z)
    (a : beta r z ∣ ev (y:Eis) E) :
    ∃ H, Factors n c q r z A B E H := by
  have hc : c ≠ 0 := by have := f.hc.1; omega
  have p := beta_ne hr z
  rw [beta_scaled] at p a
  have t₁ : N (n:Eis) (turn A)=(c:Eis)*(y+z) := by
    rw [norm_turn,f.norm,Int.cast_mul,Int.cast_add]
  have t₂ : N (n:Eis) E=W*q*(star W*r+z) := by rw [e,beta_scaled]; ring
  have t₃ : (y:Eis)+z ∣ ev (star W*r) (turn A) := by
    rw [ev_turn,←Int.cast_add]
    exact map_dvd (Int.castRingHom Eis) f.eval
  obtain ⟨H,hH⟩ := fill (turn_form he) (by rw [←Int.cast_add]; exact_mod_cast hs)
    (right_ne_zero_of_mul p) (Int.cast_ne_zero.mpr hc) t₁ t₂ t₃
    ((dvd_mul_left _ _).trans a) f.rotated_eq
  exact ⟨H,⟨f.eq,hH,e⟩⟩

theorem encode (hn : ¬∃ i : ℤ, i^3=n) (hr : r ≠ 0) (he : form k r y z=n) :
    ∃ c q A B E H, Packet n k c q r z A B E H ∧ N n A=c*(y+z) := by
  have hs : y+z ≠ 0 := by
    intro v
    have a : y = -z := by omega
    exact hn ⟨r,by unfold form at he; rw [a] at he; linear_combination he⟩
  obtain ⟨c,A,B,f⟩ := left hn he
  obtain ⟨q,E,b,e,a⟩ := right hn hr he
  obtain ⟨H,h⟩ := combine hr hs he f e a
  have hc : c ≠ 0 := by have := f.hc.1; omega
  have h₁ : N n A ≠ 0 := f.norm.symm ▸ mul_ne_zero hc hs
  refine ⟨c,q,A,B,E,H,⟨h,f.hc,b,hr,?_⟩,f.norm⟩
  apply mul_left_cancel₀ (mul_ne_zero h₁ (EisensteinResidual.norm_pos (beta_ne hr z)).ne')
  rw [h.scalar k b.1,f.norm,error_eq,he,sub_self,mul_zero,mul_zero,mul_zero]

#print axioms turn_form
#print axioms combine
#print axioms encode

end Piv

end ThreeCubesResearch.QC

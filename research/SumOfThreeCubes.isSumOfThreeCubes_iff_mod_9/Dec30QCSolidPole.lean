import Dec30QCSolidPrime

/-! A pole away from three forces a common rational prime in the first and last entries of the isotropic column. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

def Clean (a c : Eis) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p:Eis) ∣ a ∧ (p:Eis) ∣ c)

variable {q a b c : Eis} {x y z d : ℤ}

theorem other_minors (h : Column q a b c x y z) (hc : c ≠ 0) :
    (y+z:Eis)*b^2-beta y z*a*c-(W-star W)*x*b*c=q*star a ∧
    beta y z*a^2+(W-1)*x*a*b-star (beta y z)*b*c=q*star b := by
  have h₁ : (y+z:Eis)*b^2-beta y z*a*c-(W-star W)*x*b*c=q*star a := by
    apply mul_left_cancel₀ (star_ne_zero.mpr hc)
    linear_combination star a*h.wedge +
      ((y+z:Eis)*b+star W*x*c)*h.iso - c*h.orth
  refine ⟨h₁,?_⟩
  apply mul_left_cancel₀ hc
  linear_combination -a*h₁-b*h.wedge-q*h.iso

theorem int_dvd {p : ℕ} {m : ℤ} (h : (p:ℤ) ∣ m) : (p:Eis) ∣ (m:Eis) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,by push_cast; rfl⟩

theorem pole {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (h : Column ((d:Eis)*q) a b c x y z)
    (hc : c ≠ 0) (pe : (p:ℤ) ∣ y+z) (px : (p:ℤ) ∣ x) (pd : (p:ℤ) ∣ d)
    (py : ¬(p:ℤ) ∣ y) : (p:Eis) ∣ a ∧ (p:Eis) ∣ c := by
  have pu := prime hp
  have hb : ¬(p:ℤ) ∣ (beta y z).norm := by
    intro he
    rw [norm_formula] at he
    change (p:ℤ) ∣ y^2-y*z+z^2 at he
    have hd : (p:ℤ) ∣ 3*y^2 := by
      rw [show 3*y^2=(y^2-y*z+z^2)+(y+z)*(2*y-z) by ring]
      exact dvd_add he (dvd_mul_of_dvd_left pe _)
    exact py (pu.dvd_of_dvd_pow ((pu.dvd_mul.mp hd).resolve_left (away hp hp3)))
  have px' : (p:Eis) ∣ (x:Eis) := by exact int_dvd px
  have pe' : (p:Eis) ∣ (y+z:Eis) := by rw [←Int.cast_add]; exact int_dvd pe
  have pd' : (p:Eis) ∣ (d:Eis) := by exact int_dvd pd
  have ct : (p:Eis) ∣ c := by
    apply reduced pu (away hp hp3)
    apply cancel_eis (x:=star (beta y z)) pu (by rw [norm_star]; exact hb)
    rw [show star (beta y z)*c^2=(d:Eis)*q*star c -
      (1-star W)*x*a*c+(y+z:Eis)*a*b by linear_combination h.wedge]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pd' _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right px' _) _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pe' _) _)
  refine ⟨?_,ct⟩
  apply reduced pu (away hp hp3)
  apply cancel_eis pu hb
  rw [show beta y z*a^2=(d:Eis)*q*star b-(W-1)*x*a*b+star (beta y z)*b*c by
    linear_combination (other_minors h hc).2]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pd' _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right px' _) _) _))
    (dvd_mul_of_dvd_right ct _)

#print axioms other_minors
#print axioms pole

end Flag.Solid

end ThreeCubesResearch.QC

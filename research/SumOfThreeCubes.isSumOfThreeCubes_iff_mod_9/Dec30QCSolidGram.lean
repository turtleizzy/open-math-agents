import Dec30QCSolidCore

/-! The twist norm is quadratic in the first and last column entries and the marked middle entry. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

variable {q a b c : Eis} {x y z : ℤ}

theorem gram (h : Column q a b c x y z) (hc : c ≠ 0) :
    q*star q=star a*(3*(x:Eis)^2*a+
      star (beta y z)*((y+z:Eis)*b+(1-W)*x*c))+
      star c*((1-star W)*x*beta y z*a+beta y z*star (beta y z)*c)+
      star b*(y+z:Eis)*beta y z*a := by
  have hw : (1-star W)*(1-W)=3 := by linear_combination Wnorm-Wtrace
  have hg := congrArg star h.wedge
  rw [star_sub,star_add,star_mul,star_star,star_pow,star_mul,star_mul,star_mul,
    star_sub,star_one,star_star,star_intCast,star_mul,star_mul,star_add,star_intCast,
    star_intCast,star_mul,star_star] at hg
  apply mul_left_cancel₀ (mul_ne_zero hc (star_ne_zero.mpr hc))
  linear_combination -(star q*c)*h.wedge-
    (star (beta y z)*c^2+(1-star W)*x*a*c-(y+z:Eis)*a*b)*hg+
    a*star a*(x:Eis)^2*c*star c*hw+
    (y+z:Eis)*a*star a*(h.orth-(x:Eis)*h.iso)-
    (y+z:Eis)*(star (beta y z)*star a*c+beta y z*star c*a)*h.iso

theorem star_div {p : ℕ} {u : Eis} (h : (p:Eis) ∣ u) : (p:Eis) ∣ star u := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨star w,by simp [mul_comm]⟩

theorem common {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (h : Column q a b c x y z) (hc : c ≠ 0)
    (pa : (p:Eis) ∣ a) (pc : (p:Eis) ∣ c) : (p:ℤ)^2 ∣ q.norm := by
  have eb : (p:Eis) ∣ (y+z:Eis)*b := by
    apply reduced (show Prime (p:ℤ) from prime hp) (away hp hp3)
    rw [Int.cast_natCast,mul_pow,sq (y+z:Eis),_root_.mul_assoc]
    apply dvd_mul_of_dvd_right
    rw [show (y+z:Eis)*b^2=q*star a+beta y z*a*c+(W-star W)*x*b*c by
      linear_combination (other_minors h hc).1]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (star_div pa) _)
      (dvd_mul_of_dvd_right pc _)) (dvd_mul_of_dvd_right pc _)
  have es : (p:Eis) ∣ star b*(y+z:Eis) := by
    simpa only [star_mul,star_add,star_intCast] using star_div eb
  have hq : (((p:ℤ)^2:ℤ):Eis) ∣ (q.norm:Eis) := by
    rw [Int.cast_pow,Int.cast_natCast,sq,NormGrid.norm_eis,gram h hc]
    refine dvd_add (dvd_add (mul_dvd_mul (star_div pa) ?_) (mul_dvd_mul (star_div pc) ?_))
      (mul_dvd_mul (dvd_mul_of_dvd_left es _) pa)
    · exact dvd_add (dvd_mul_of_dvd_right pa _)
        (dvd_mul_of_dvd_right (dvd_add eb (dvd_mul_of_dvd_right pc _)) _)
    · exact dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pc _)
  simpa using (components.mp hq).1

#print axioms gram
#print axioms common

end Flag.Solid

end ThreeCubesResearch.QC

import Dec30QCSolidForm

/-! Two consecutive quadratic norm zeros force an Eisenstein derivative condition away from three. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

theorem norm_cast_dvd {m : ℤ} {v : Eis} (h : m ∣ v.norm) :
    (m:Eis) ∣ v*star v := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,by rw [←NormGrid.norm_eis,hl,Int.cast_mul]⟩

theorem trace_diff {p : ℤ} (hp : p ≠ 0) {b u : Eis}
    (h : p^2 ∣ b.norm) (g : p^2 ∣ (b+(p:Eis)*u).norm) :
    (p:Eis) ∣ star b*u+b*star u := by
  obtain ⟨v,hv⟩ := norm_cast_dvd h
  obtain ⟨w,hw⟩ := norm_cast_dvd g
  rw [star_add,star_mul,star_intCast] at hw
  rw [Int.cast_pow] at hv hw
  refine ⟨w-v-u*star u,?_⟩
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hp : (p:Eis) ≠ 0)
  linear_combination hw-hv

theorem tangent {p k : ℤ} (hp : Prime p) (hp3 : ¬p ∣ 3) (hk : ¬p ∣ k)
    {b u v : Eis} (h : p^2 ∣ b.norm)
    (g : p^2 ∣ (b+(p:Eis)*((k:Eis)*u+(p:Eis)*v)).norm) :
    (p:Eis) ∣ star b*u := by
  have a := trace_diff hp.ne_zero h g
  rw [star_add,star_mul,star_intCast,star_mul,star_intCast] at a
  have c : (p:Eis) ∣ star b*u+b*star u := by
    apply cancel_int hp hk
    rw [show (k:Eis)*(star b*u+b*star u)=
      star b*((k:Eis)*u+(p:Eis)*v)+b*(star u*k+star v*p)-
      (p:Eis)*(star b*v+b*star v) by ring]
    exact dvd_sub a (dvd_mul_right _ _)
  apply reduced hp hp3
  rw [show (star b*u)^2=star b*u*(star b*u+b*star u)-b*star b*(u*star u) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right c _) (dvd_mul_of_dvd_left
    (norm_cast_dvd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)) _)

namespace Form
variable (g : Form)

theorem taylor (p k z : ℤ) :
    ∃ u : Eis, g.val (z+k*p) =
      g.val z+(p:Eis)*((k:Eis)*g.deriv z+(p:Eis)*u) := by
  refine ⟨(k:Eis)^2*(3*(g.r+(z:Eis))+(k:Eis)*p),?_⟩
  rw [shifted,shifted,deriv]
  push_cast
  ring

theorem repeated {p k z : ℤ}
    (hp : Prime p) (hp3 : ¬p ∣ 3) (hk : ¬p ∣ k)
    (h : p^2 ∣ (g.val z).norm) (h' : p^2 ∣ (g.val (z+k*p)).norm) :
    (p:Eis) ∣ star (g.val z)*g.deriv z := by
  obtain ⟨u,hu⟩ := g.taylor p k z
  rw [hu] at h'
  exact tangent hp hp3 hk h h'

end Form

#print axioms tangent
#print axioms Form.repeated

end Flag.Solid

end ThreeCubesResearch.QC

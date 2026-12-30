import Dec30QCSolidTangent
import Dec30QCSolidLeading

/-! The explicit integer avoiding collisions of the norm and its derivative is nonzero for a suitable shift. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

namespace Form
variable (g : Form)

theorem bezout (z : ℤ) :
    3*g.disc = (3*(g.w+2*g.v*(g.r+(z:Eis))))*g.val z-
      ((g.r+(z:Eis))*g.w+2*g.v*(g.r+(z:Eis))^2-4*g.v^2)*g.deriv z := by
  rw [shifted,deriv,disc]
  ring

theorem collision {p z k : ℤ}
    (hp : Prime p) (hp3 : ¬p ∣ 3) (hk : ¬p ∣ k)
    (h : p^2 ∣ (g.val z).norm) (h' : p^2 ∣ (g.val (z+k*p)).norm) :
    p ∣ g.det := by
  by_cases hd : p ∣ g.disc.norm
  · exact dvd_mul_of_dvd_left hd _
  apply dvd_mul_of_dvd_right
  apply g.divides (z:=z)
  have r := g.repeated hp hp3 hk h h'
  have s := norm_cast_dvd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)
  have e : (p:Eis) ∣ star (g.val z) := by
    apply cancel_eis hp hd
    apply cancel_int hp hp3
    rw [Int.cast_ofNat,←_root_.mul_assoc,g.bezout z]
    rw [show ∀ a b u v : Eis, (a*u-b*v)*star u=a*(u*star u)-b*(star u*v) by
      intros; ring]
    exact dvd_sub (dvd_mul_of_dvd_right s _) (dvd_mul_of_dvd_right r _)
  obtain ⟨a,ha⟩ := e
  exact ⟨star a,by simpa [star_mul,mul_comm] using congrArg star ha⟩

open NormGrid

theorem nonzero {n : ℤ} {R : Vec Eis} (hn : ¬∃ i : ℤ, i^3=n)
    (hs : R.s ≠ 0) (hr : (form n R).res ≠ 0) : (form n R).det ≠ 0 := by
  have hu := nonvanishing (B:=⟨R.s,-R.t,0⟩) hn (.inl hs)
  have he : (form n R).disc=(n:Eis)^2*(N (n:Eis) ⟨R.s,-R.t,0⟩)^2 := by
    simp only [form,disc,N]
    ring
  have h₁ : (n:Eis) ≠ 0 := Int.cast_ne_zero.mpr (by
    intro e
    exact hn ⟨0,by simp [e]⟩)
  exact mul_ne_zero (EisensteinResidual.norm_pos (by
    rw [he]; exact mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ hu))).ne' hr

end Form

#print axioms Form.collision
#print axioms Form.nonzero

end Flag.Solid

end ThreeCubesResearch.QC

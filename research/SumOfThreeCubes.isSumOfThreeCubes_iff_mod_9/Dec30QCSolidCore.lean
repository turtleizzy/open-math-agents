import Dec30QCSolidWedge

/-! A primitive isotropic column removes the final scalar divisibility without any bound on the twist. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

structure Core (n : ℤ) (q a b c : Eis) (L e : ℤ) : Prop where
  clean : Clean a c
  iso : star a*a+star c*b+star b*c=0
  ct : ¬3 ∣ (ofColumn q a b c).T
  first : let k := ofColumn q a b c
          3*k.B*L= -k.H
  second : let k := ofColumn q a b c
           k.P*e=k.U+k.V-3*k.S*L
  level : let k := ofColumn q a b c
          k.T^3*n=k.level L e

namespace Core
variable {n L e : ℤ} {q a b c : Eis} (h : Core n q a b c L e)
include h

theorem tn : (ofColumn q a b c).T ≠ 0 := by have := h.ct; omega

theorem integral :
    let k := ofColumn q a b c
    k.T^2 ∣ Xnum k L e ∧ k.T^2 ∣ k.Y L e ∧ k.T^2 ∣ k.Z L e := by
  let k := ofColumn q a b c
  have hc : c ≠ 0 := by
    intro e
    exact h.tn (by change c.norm=0; simp [e])
  have hd : ¬3 ∣ k.T^2 := by
    intro h₁
    exact h.ct ((show Prime (3:ℤ) from prime (by decide : Nat.Prime 3)).dvd_of_dvd_pow h₁)
  exact clear (sq_pos_of_ne_zero h.tn) hd ⟨e,sum_pair k h.second⟩
    (cubic k h.first h.second h.level) (scaled h.iso hc h.tn h.first h.second) hc h.clean

theorem recovers :
    let k := ofColumn q a b c
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ e=y+z ∧
      k.T*x=L+k.A*e ∧ k.T^2*y=k.Y L e :=
  (ofColumn q a b c).recover h.tn h.first h.second h.integral.2.1 h.level

end Core

#print axioms Core.integral
#print axioms Core.recovers

end Flag.Solid

end ThreeCubesResearch.QC

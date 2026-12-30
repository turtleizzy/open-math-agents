import Dec30QCCoxFill
import Dec26GridLift

/-! The real factor of a column lift meets the complementary evaluation lattice. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

variable {n x y z : ℤ} {p q : Eis} {A D : Vec ℤ} {B E : Vec Eis}

theorem away (hn : ¬∃ i : ℤ, i^3=n) (he : x^3+y^3+z^3=n) :
    y+z ≠ 0 ∧ beta y z ≠ 0 := by
  have u : x^3+(y+z)*(beta y z).norm=n := by
    have v : y^3+z^3=(y+z)*(beta y z).norm := pair_cube (beta y z)
    linear_combination he-v
  exact ⟨fun e => hn ⟨x,by simpa [e] using u⟩,fun e => hn ⟨x,by simpa [e] using u⟩⟩

theorem eval_real (h : Lift n p A B (beta y z) x) (hβ : beta y z ≠ 0) :
    y+z ∣ ev x A := by
  have e : sc (beta y z).norm A = mul n (thetaSub x) (adj n (R n B)) := by
    apply sc_inj (EisensteinResidual.norm_pos h.nonzero).ne'
    rw [sc_sc,←map_mul,←h.col,←norm_R,←cancel_adj n (R n B) A]
    rw [NormGrid.mul_comm n (R n B) A]
    rw [h.row,mul_sc]
  have k : n-x^3=(y+z)*(beta y z).norm := by
    rw [←h.sound,pair_cube]
    simp [beta]
  refine ⟨(adj n (R n B)).t,?_⟩
  apply mul_left_cancel₀ (EisensteinResidual.norm_pos hβ).ne'
  rw [←sc_ev,e,eval_mul,k]
  simp [ev,thetaSub]
  ring

def realArm (n a : ℤ) (A : Vec ℤ) (B : Vec Eis) : Vec ℤ :=
  delta (adj n A) (sc a (R n B))

theorem arm_real (h : Lift n p A B (beta y z) x) :
    mul n A (realArm n p.norm A B)=sc (p.norm^2) (plane (x+y+z)) := by
  have hN : N n A=p.norm^2*(y+z) := h.balance
  rw [realArm,mul_delta,mul_adj',sc_mul,h.row,hN]
  apply Vec.ext <;> simp only [sc,thetaSub,plane,delta,scalar] <;> ring

theorem real_fill (hn : ¬∃ i : ℤ, i^3=n)
    (h : Lift n p A B (beta y z) x) (g : Lift n q D E (beta x z) y) :
    ∃ V, mul n D V=sc (q.norm^2) (realArm n p.norm A B) ∧
      mul n A V=sc (p.norm^2) (realArm n q.norm D E) := by
  have he : x^3+y^3+z^3=n := by
    have e : y^3+z^3+x^3=n := h.sound
    linear_combination e
  obtain ⟨h₀,hβ⟩ := away hn he
  obtain ⟨h₁,hγ⟩ := away (x:=y) (y:=x) (z:=z) hn (by rw [add_comm (y^3),he])
  have t := arm_real g
  rw [add_comm y x] at t
  simpa only [sc_one] using
    fill (c:=1) (l:=p.norm^2) (m:=q.norm^2) (P:=A) (D:=D) he h₀ h₁
      (pow_ne_zero _ (EisensteinResidual.norm_pos h.nonzero).ne')
      (pow_ne_zero _ (EisensteinResidual.norm_pos g.nonzero).ne')
      h.balance g.balance (eval_real h hβ) (eval_real g hγ) (arm_real h)
      (T:=realArm n q.norm D E) (by rw [mul_one,t])

#print axioms eval_real
#print axioms real_fill

end Cox

end ThreeCubesResearch.QC

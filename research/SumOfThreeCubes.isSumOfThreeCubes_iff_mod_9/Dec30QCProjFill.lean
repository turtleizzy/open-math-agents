import Dec30QCProjFactor
import Dec30QCProjQuad

/-! The two integral fillings imply the projected equation without a denominator condition. -/
namespace ThreeCubesResearch.QC

namespace Proj

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n x y z c : ℤ} {q : Eis} {A B D : Vec ℤ} {E : Vec Eis}

theorem combine (n : ℤ) (q : Eis) (A B : Vec ℤ) :
    delta (sc (q.norm:Eis) (sc (star q) (sc (W*q) (rotated n A B))))
      (sc (((q.norm^2:ℤ):Eis)) (sc (W-1) (adj (n:Eis) (turn A))))=
    turn (sc (q.norm^2) (left n A B)) := by
  have u : turn (left n A B)=delta (adj (n:Eis) (turn A)) (turn B) := by
    rw [←turn_adj]
    apply Vec.ext <;> simp only [turn,left,delta,Int.cast_sub] <;> ring
  rw [turn_sc,u,rotated,Int.cast_pow,NormGrid.norm_eis]
  apply Vec.ext <;> simp only [delta,sc]
  · linear_combination -q^2*(star q)^2*(turn B).r*Wnorm
  · linear_combination -q^2*(star q)^2*(turn B).s*Wnorm
  · linear_combination -q^2*(star q)^2*(turn B).t*Wnorm

theorem fill_both (hn : ¬∃ i : ℤ, i^3=n) (he : x^3+y^3+z^3=n)
    (f : Factor n c x y z A B) (g : Lift n q D E (beta x z) y) (ed : beta x z ∣ ev (y:Eis) E) :
    ∃ V H, Quad n c q ⟨A,D,V,E,H⟩ := by
  have hc : c ≠ 0 := by have := f.hc.1; omega
  have h₀ := (Cox.away hn he).1
  obtain ⟨h₁,hγ⟩ := Cox.away (x:=y) (y:=x) (z:=z) hn (by rw [add_comm (y^3),he])
  have t := arm_real g
  rw [add_comm y x] at t
  obtain ⟨V,hV,eV⟩ := fill (c:=1) (l:=c) (m:=q.norm^2) (P:=A) (D:=D) he h₀ h₁ hc
    (pow_ne_zero _ (EisensteinResidual.norm_pos g.nonzero).ne') f.norm g.balance
    f.eval (eval_real g hγ) f.left_eq (T:=realArm n q.norm D E) (by rw [mul_one,t])
  rw [sc_one] at eV
  have e : (star W*x)^3+(y:Eis)^3+(z:Eis)^3=n := by
    rw [mul_pow,Z3,one_mul,←Int.cast_pow,←Int.cast_pow,←Int.cast_pow,
      ←Int.cast_add,←Int.cast_add,he]
  rw [beta_scaled] at hγ ed
  have t₁ : N (n:Eis) (turn A)=(c:Eis)*(y+z) := by
    rw [norm_turn,f.norm,Int.cast_mul,Int.cast_add]
  have t₂ : N (n:Eis) E=W*q*(star W*x+z) := by rw [g.col,beta_scaled]; ring
  have t₃ : (y:Eis)+z ∣ ev (star W*x) (turn A) := by
    rw [ev_turn,←Int.cast_add]
    exact map_dvd (Int.castRingHom Eis) f.eval
  obtain ⟨H,hH,eH⟩ := fill e (by rw [←Int.cast_add]; exact_mod_cast h₀)
    (right_ne_zero_of_mul hγ) (Int.cast_ne_zero.mpr hc) (mul_ne_zero Wne g.nonzero)
    t₁ t₂ t₃ ((dvd_mul_left _ _).trans ed) f.rotated_eq (arm_right g)
  refine ⟨V,H,eV,eH,?_⟩
  dsimp only
  rw [hH,hV,combine]

#print axioms combine
#print axioms fill_both

end Proj

end ThreeCubesResearch.QC

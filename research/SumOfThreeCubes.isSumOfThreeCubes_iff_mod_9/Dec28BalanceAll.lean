import Dec28BalanceMeasured
import Dec28BalancePath
import Dec28BalanceStart

/-! A moving integral divisor of the same order as the cube base at every signed level. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

def Family (n C D : ℤ) (T : Eis) :=
  ∃ k g : ℤ, 0<k ∧ 0<g ∧ ∃ (Y d : ℕ → ℤ) (X : ℕ → Eis),
    Size k g C D T Y d X ∧ ∀ i, Y i^3-n=d i*(X i).norm

variable {n C D : ℤ} {T : Eis} {U : Vec ℤ}

theorem Data.family (h : Data n C D U)
    (r : ∃ a b : ℤ, 0<a ∧ ∀ i : ℕ, ∃ Y d : ℤ, ∃ V : Eis, Row n C D (a*i+b) Y d T V U)
    (p : 0<T.norm) : Family n C D T := by
  obtain ⟨a,b,ha,w⟩ := r
  choose Y d V hv using w
  have ds := h.dpos
  have cs := h.cpos
  have en := h.anonzero
  refine ⟨Scale n C D T.norm,Gain a C,?_,?_,Y,d,fun i => T*V i,measured hv,fun i => (hv i).eq⟩
  · unfold Scale
    exact mul_pos (mul_pos (sq_pos_of_ne_zero en) (by positivity)) p
  unfold Gain
  positivity

theorem Data.local_family (h : Data n C D U) (p : Local n C D 1 T) :
    Family n C D T := by
  apply h.family _ p.pos
  obtain ⟨a,b,pa,w⟩ := h.path p (by decide) ⟨0,1,by ring⟩
  exact ⟨a,b,pa,fun i => by
    obtain ⟨Y,d,V,e,_⟩ := w i
    exact ⟨Y,d,V,e⟩⟩

theorem balanced {n : ℤ} (ne : n≠0) :
    ∃ s C D t : ℤ, (s=1 ∨ s= -1) ∧ 0<C ∧ 0<D ∧ C^2<t^2 ∧
      Family (s*n) C D ⟨t,t⟩ ∧
      ∀ T : Eis, Local (s*n) C D 1 T → Family (s*n) C D T := by
  obtain ⟨s,sg,C,D,U,h,u⟩ := oriented_start ne
  let t := N (s*n) U
  let T : Eis := ⟨t,t⟩
  have g : W (s*n) C D = t^2 := W_square h
  have v : T.norm=W (s*n) C D := by
    rw [norm_formula,g]
    unfold T
    ring
  refine ⟨s,C,D,t,sg,h.cpos,h.dpos,g ▸ u,?_,fun _ p => h.local_family p⟩
  have vp : 0<T.norm := by rw [v];exact h.wpos
  apply h.family _ vp
  obtain ⟨a,b,pa,w⟩ := progression (M:=1) (w:=1) h (by rw [mul_one,v]) vp
    (by decide) ⟨0,1,by ring⟩
  exact ⟨a,b,pa,fun i => by
    obtain ⟨Y,d,V,e,_⟩ := w i
    exact ⟨Y,d,V,e⟩⟩

#print axioms Data.local_family
#print axioms balanced

end ThreeCubesResearch.CubicBalance

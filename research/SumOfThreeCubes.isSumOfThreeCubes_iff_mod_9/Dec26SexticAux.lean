import Dec26SexticReduced

/-! Recover a point on a second cubic from the normalized parameters.
The condition depends on the output triple, not the choices of parameters. -/

namespace ThreeCubesResearch.SexticCubic

def P (n A B p q : ℚ) := -3*n*p^2+2*(B+6*n)*p*q+(A+6*n)*q^2

set_option maxHeartbeats 850000 in
theorem polar (n A B p q : ℚ) :
    P n A B p q^3-3*H n A B p q*P n A B p q*q^2+G n A B p q*q^3 =
      -27*n*F n A B p q^2 := by
  unfold P H G F
  ring

def Aux (n s z r : ℚ) : Prop :=
  ∃ U V : ℚ, 3*s*U^3-3*z*U*V^2+r*V^3= -3*s*n

def Chart (n s z r : ℚ) : Prop :=
  ∃ A B d p q u : ℚ, s≠0 ∧ d≠0 ∧ u≠0 ∧
    L n A B=s*d^2 ∧ M n A B=(s*d)^3 ∧ F n A B p q=u^3 ∧
    h n A B s d p q=3*u^2*z ∧ j n A B s d p q=9*u^3*r

variable {n s z r : ℚ}

theorem chart_aux (ct : Chart n s z r) : Aux n s z r := by
  obtain ⟨A,B,d,p,q,u,_,_,hu,hl,hm,hf,hh,hj⟩ := ct
  obtain ⟨h₁,h₂,_⟩ := normalized hl hm p q
  have he := polar n A B p q
  rw [h₁,h₂,hh,hj,hf] at he
  refine ⟨P n A B p q/(3*u^2),s*d*q/u,?_⟩
  field_simp
  linear_combination he

theorem chart_level (ct : Chart n s z r) :
    4*z^3-3*s*r^2=s^3+4*n := by
  obtain ⟨A,B,d,p,q,u,hs,hd,hu,hl,hm,hf,hh,hj⟩ := ct
  have he := triple hl hm hf hs hd hu
  rw [hh,hj,mul_div_cancel_left₀ _ (mul_ne_zero (by decide) (pow_ne_zero 2 hu)),
      mul_div_cancel_left₀ _ (mul_ne_zero (by decide) (pow_ne_zero 3 hu))] at he
  exact he

theorem aux_swap (a : Aux n s z r) : Aux n s z (-r) := by
  obtain ⟨p,q,hp⟩ := a
  exact ⟨p,-q,by linear_combination hp⟩

#print axioms polar
#print axioms chart_aux
#print axioms chart_level
#print axioms aux_swap

end ThreeCubesResearch.SexticCubic

import Dec27GEHesseSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A weighted split source and an unbounded Pell family in residue 3 modulo 9. -/

namespace ThreeCubesResearch.GESwitch

theorem weighted_switch {a b c h P k x : ℤ} (hs : a+b=P*c^4)
    (hk : k=P*c*(a^2-a*b+b^2)-x^3) (hm : k*h=3*P*a*b) :
    ((1-c*h)*x)^3+(h*a-P*c^3)^3+(h*b-P*c^3)^3 =
      (P*c^3)^3-2*x^3-3*k := by
  linear_combination (3-3*c*h+3*c^2*h^2-c^3*h^3)*hk +
    c*(c^2*h^2-3*c*h+3)*hm +
    ((a^2-a*b+b^2)*h^3+3*(a+b)*P*c*(1-c*h)+3*P^2*c^5)*hs

theorem ninth (c : ℤ) :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3 =
      (3*c^3)^3-2*(3*c*(c^2-c+1)-1)^3-3 := by
  let x := 3*c*(c^2-c+1)-1
  let a := x-c
  let b := c*x+1-c
  have hs : a+b=3*c^4 := by unfold a b x; ring
  have hk : 1=3*c*(a^2-a*b+b^2)-x^3 := by unfold a b x; ring
  have h := weighted_switch hs hk (one_mul _)
  refine ⟨_,_,_,h.trans ?_⟩
  unfold x
  ring

private def nextM (m D : ℤ) :=
  m+82096939923616800*(253*m-512)+1305831768965647560*D

private def nextD (m D : ℤ) :=
  1305831768965647560*(253*m-512)+20770525800675050401*D

private theorem step (m D : ℤ) :
    (nextD m D)^2-(253*(nextM m D)^2-1024*(nextM m D)+64) =
      D^2-(253*m^2-1024*m+64) := by
  unfold nextM nextD
  ring

theorem pell (N : ℕ) :
    ∃ m D : ℤ, 380+N ≤ m ∧ 6012 ≤ D ∧ m%30=20 ∧ D%30=12 ∧
      D^2=253*m^2-1024*m+64 := by
  induction N with
  | zero => exact ⟨380,6012,by decide⟩
  | succ N ih =>
    obtain ⟨m,D,hm,hD,h₁,h₂,he⟩ := ih
    refine ⟨nextM m D, nextD m D, ?_, ?_, ?_, ?_, ?_⟩
    · unfold nextM; omega
    · unfold nextD; omega
    · unfold nextM; omega
    · unfold nextD; omega
    · exact sub_eq_zero.mp ((step m D).trans (sub_eq_zero.mpr he))

theorem pell_source {m D : ℤ} (h₁ : m%30=20) (h₂ : D%30=12)
    (he : D^2=253*m^2-1024*m+64) :
    ∃ a b P : ℤ, m=5*P ∧ a+b=P*5^4 ∧ a-b=D ∧
      1=P*5*(a^2-a*b+b^2)-(16*m-1)^3 ∧ ¬5∣D := by
  refine ⟨(125*m+D)/2,(125*m-D)/2,m/5,by omega,by omega,by omega,?_,by omega⟩
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  have ha : 2*((125*m+D)/2)=125*m+D := by omega
  have hb : 2*((125*m-D)/2)=125*m-D := by omega
  have hp : (m/5)*5=m := by omega
  rw [hp]
  set a := (125*m+D)/2
  set b := (125*m-D)/2
  rw [show 4*(1:ℤ) = 4 by ring,
      show 4*(m*(a^2-a*b+b^2)-(16*m-1)^3) =
        m*((2*a)^2-(2*a)*(2*b)+(2*b)^2)-4*(16*m-1)^3 by ring, ha,hb]
  linear_combination -3*m*he

theorem pell_level {m D : ℤ} (h₁ : m%30=20) (h₂ : D%30=12)
    (he : D^2=253*m^2-1024*m+64) :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=(25*m)^3-2*(16*m-1)^3-3 := by
  obtain ⟨a,b,P,hP,hs,_,hk,_⟩ := pell_source h₁ h₂ he
  have h := weighted_switch hs hk (one_mul _)
  refine ⟨_,_,_,h.trans ?_⟩
  rw [hP]
  ring

theorem pell_unbounded (N : ℕ) :
    ∃ m D n : ℤ, (N:ℤ)<m ∧ m<n ∧ n%9=3 ∧
      m%30=20 ∧ D%30=12 ∧ D^2=253*m^2-1024*m+64 ∧
      n=(25*m)^3-2*(16*m-1)^3-3 ∧ ∃ X Y Z : ℤ, X^3+Y^3+Z^3=n := by
  obtain ⟨m,D,hm,_,h₁,h₂,he⟩ := pell N
  refine ⟨m,D,_,by omega,?_,?_,h₁,h₂,he,rfl,pell_level h₁ h₂ he⟩
  · have hm' : 0<m := by omega
    rw [show (25*m)^3-2*(16*m-1)^3-3 =
      m+(7433*m^3+1536*m^2-97*m-1) by ring]
    nlinarith [show 0<m^3 by positivity, show (m-1)^2 ≥ 0 by positivity]
  · have h : m=30*(m/30)+20 := by omega
    let j := m/30
    have hj : m=30*j+20 := h
    rw [hj, show (25*(30*j+20))^3-2*(16*(30*j+20)-1)^3-3 =
      9*(22299000*j^3+44751600*j^2+29936480*j+6675164)+3 by ring]
    omega

#print axioms weighted_switch
#print axioms ninth
#print axioms pell
#print axioms pell_source
#print axioms pell_level
#print axioms pell_unbounded

end ThreeCubesResearch.GESwitch

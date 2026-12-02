module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Residue-field inputs to division on a radial plane at a prime
congruent to minus one modulo a power of three. -/
namespace ThreeCubesResearch.RadialInertDivision

variable {F : Type*} [Field F]

/-- The pair for the radial plane, selected from the three coordinates. -/
public theorem select_pair (a b c : F) (hthree : (3:F)≠0)
    (hf : a^3+b^3+c^3=0) (hn : ¬(a=0 ∧ b=0 ∧ c=0)) :
    (a≠b ∧ a+b≠0 ∧ c≠0) ∨ (a≠c ∧ a+c≠0 ∧ b≠0) ∨
    (b≠c ∧ b+c≠0 ∧ a≠0) := by
  have hab (hc : c≠0) : a+b≠0 := by
    intro h
    have hb : b = -a := by linear_combination h
    rw [hb] at hf
    have h0 : c^3=0 := by linear_combination hf
    exact hc ((pow_eq_zero_iff (by decide : 3≠0)).mp h0)
  have hac (hb : b≠0) : a+c≠0 := by
    intro h
    have hc : c = -a := by linear_combination h
    rw [hc] at hf
    have h0 : b^3=0 := by linear_combination hf
    exact hb ((pow_eq_zero_iff (by decide : 3≠0)).mp h0)
  by_cases hc : c=0
  · subst c
    have ha : a≠0 := by
      intro h
      subst a
      simp at hf
      exact hn ⟨rfl,hf,rfl⟩
    have hb : b≠0 := by
      intro h
      subst b
      simp at hf
      exact ha hf
    exact Or.inr (Or.inl ⟨ha,by simpa using ha,hb⟩)
  by_cases hh : a=b
  · subst b
    have ha : a≠0 := by
      intro h
      subst a
      simp at hf
      exact hc hf
    have hne : a≠c := by
      intro h
      subst c
      have h0 : (3:F)*a^3=0 := by linear_combination hf
      exact ha ((pow_eq_zero_iff (by decide : 3≠0)).mp
        ((mul_eq_zero.mp h0).resolve_left hthree))
    exact Or.inr (Or.inl ⟨hne,hac ha,ha⟩)
  exact Or.inl ⟨hh,hab hc,hc⟩

/-- Each ordinate has precisely one abscissa when cubing is bijective. -/
public theorem ordinate_bijective (B : F) (hc : Function.Bijective (fun x : F => x^3)) :
    Function.Bijective (fun P : {p : F × F // p.2^2=p.1^3+B} => P.val.2) := by
  constructor
  · intro P Q h
    have ey : P.val.2=Q.val.2 := h
    have ex : P.val.1^3=Q.val.1^3 := by
      have hp := P.property
      have hq := Q.property
      rw [ey] at hp
      linear_combination hq-hp
    exact Subtype.ext (Prod.ext (hc.1 ex) ey)
  · intro y
    obtain ⟨x,hx⟩ := hc.2 (y^2-B)
    exact ⟨⟨(x,y),by change y^2=x^3+B; linear_combination -hx⟩,rfl⟩

/-- Over a field of characteristic other than two and three, injective
cubing rules out square roots of minus three. -/
public theorem no_sqrt_neg_three (hc : Function.Injective (fun x : F => x^3))
    (h₂ : (2:F)≠0) (h₃ : (3:F)≠0) (u : F) : u^2≠-3 := by
  intro h
  have e : (u-1)^3=(2:F)^3 := by linear_combination (u-3)*h
  have hu : u-1=(2:F) := hc e
  have hz : (2:F)^2*3=0 := by linear_combination h-(u+3)*hu
  exact (mul_ne_zero (pow_ne_zero _ h₂) h₃) hz

/-- Nonzero abscissas satisfying the tangent three-torsion condition
force minus three to be a square as soon as the coefficient is square. -/
public theorem nonzero_three_torsion (X Y b : F) (hx : X≠0) (hb : b≠0)
    (h₃ : (3:F)≠0) (he : Y^2=X^3+b^2)
    (ht : (3*X^2)^2=3*X*(2*Y)^2) : (Y/b)^2=-3 := by
  have h : 3*X*(X^3+4*b^2)=0 := by linear_combination -ht-12*X*he
  have e := (mul_eq_zero.mp h).resolve_left (mul_ne_zero h₃ hx)
  field_simp
  linear_combination he+e

end ThreeCubesResearch.RadialInertDivision

#print axioms ThreeCubesResearch.RadialInertDivision.select_pair
#print axioms ThreeCubesResearch.RadialInertDivision.ordinate_bijective
#print axioms ThreeCubesResearch.RadialInertDivision.no_sqrt_neg_three
#print axioms ThreeCubesResearch.RadialInertDivision.nonzero_three_torsion

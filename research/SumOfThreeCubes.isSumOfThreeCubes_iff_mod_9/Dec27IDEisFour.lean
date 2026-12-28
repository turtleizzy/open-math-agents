import Dec27IDEisRotate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! Four product points with pairwise coprime denominator bounds on each
level divisible by nine. -/

namespace ThreeCubesResearch.ID.Hesse

open EisensteinResidual QuadraticAlgebra NormDivision GUCone.Approx

theorem cyclic_form (a b y : ℤ) :
    let u := y+a+b
    let v := y-2*a+b
    let w := y+a-2*b
    3*(y^3+sum ((⟨a,b⟩:Eis)^3))=u^2*w+v^2*u+w^2*v := by
  dsimp only
  simp only [sum,pow_succ,pow_zero,one_mul,re_mul,im_mul]
  ring

def C₁ (t : ℤ) : Eis := ⟨t,1⟩
def C₂ (t : ℤ) : Eis := ⟨t^2+1,t+1⟩
def C₃ (t : ℤ) : Eis := ⟨1-t-t^3,t*(t-1)⟩
def f (t : ℤ) := t^2-t+1
def g (t : ℤ) := t^4-t^3+2*t^2+t+1
def j (t : ℤ) := t^6+t^5+2*t^4-3*t^3-t+1

theorem norms (t : ℤ) :
    (C₁ t).norm=f t ∧ (C₂ t).norm=g t ∧ (C₃ t).norm=j t := by
  simp only [norm_formula,C₁,C₂,C₃,f,g,j]
  exact ⟨by ring,by ring,by ring⟩

theorem two (t : ℤ) : Product (-9*t) (-t^2-t+1) 1 (C₂ t) := by
  constructor
  · rw [map_one]
    decide
  · apply norm_pos
    intro h
    have hh : t^2+1=0 := congrArg QuadraticAlgebra.re h
    nlinarith [sq_nonneg t]
  · simp only [C₂,map_one,one_mul,sum,pow_succ,pow_zero,re_mul,im_mul]
    ring

theorem three (t : ℤ) : Product (-9*t) (t^3-t^2-t-1) 1 (C₃ t) := by
  constructor
  · rw [map_one]
    decide
  · apply norm_pos
    intro h
    have h₁ : 1-t-t^3=0 := congrArg QuadraticAlgebra.re h
    have h₂ : t*(t-1)=0 := congrArg QuadraticAlgebra.im h
    rcases mul_eq_zero.mp h₂ with ha|ha
    · rw [ha] at h₁
      norm_num at h₁
    · rw [sub_eq_zero.mp ha] at h₁
      norm_num at h₁
  · simp only [C₃,map_one,one_mul,sum,pow_succ,pow_zero,re_mul,im_mul]
    ring

theorem negate {n y : ℤ} {C : Eis} (h : Product n y 1 C) :
    Product (-n) (-y) 1 (-C) := by
  refine ⟨h.pos,by simpa using h.den,?_⟩
  rw [show (-C)^3 = -(C^3) by ring, mul_neg]
  simp only [sum,re_neg,im_neg] at *
  have he := h.level
  unfold sum at he
  linear_combination -he

private theorem coeff {a b m : ℤ} (hc : IsCoprime a m)
    (r s : ℤ) (he : r*a+s*b=m) : IsCoprime a b := by
  obtain ⟨u,v,h⟩ := hc
  exact ⟨u+v*r,v*s,by linear_combination h+v*he⟩

private theorem f_two (t : ℤ) : IsCoprime (f t) 2 := by
  apply IsCoprime.symm
  apply (Int.prime_two.coprime_iff_not_dvd).mpr
  intro h
  have e : f (t%2) ≡ f t [ZMOD 2] := by
    unfold f
    have := Int.mod_modEq t 2
    gcongr
  have q := e.trans (Int.modEq_zero_iff_dvd.mpr h)
  have hl : 0 ≤ t%2 := by omega
  have hu : t%2 < 2 := by omega
  interval_cases t%2 <;> norm_num [Int.ModEq, j, f] at q

private theorem j_mod (t m : ℤ) : j (t%m) ≡ j t [ZMOD m] := by
  have := Int.mod_modEq t m
  unfold j
  gcongr

private theorem j_two (t : ℤ) : IsCoprime (j t) 2 := by
  apply IsCoprime.symm
  apply (Int.prime_two.coprime_iff_not_dvd).mpr
  intro h
  have q := (j_mod t 2).trans (Int.modEq_zero_iff_dvd.mpr h)
  have hl : 0 ≤ t%2 := by omega
  have hu : t%2 < 2 := by omega
  interval_cases t%2 <;> norm_num [Int.ModEq, j, f] at q

private theorem j_seven (t : ℤ) (ht : t%7<5) : IsCoprime (j t) 7 := by
  apply IsCoprime.symm
  apply ((show Prime (7:ℤ) by norm_num).coprime_iff_not_dvd).mpr
  intro h
  have q := (j_mod t 7).trans (Int.modEq_zero_iff_dvd.mpr h)
  have hl : 0 ≤ t%7 := by omega
  interval_cases t%7 <;> norm_num [Int.ModEq, j, f] at q

private theorem j_eleven (t : ℤ) : IsCoprime (j t) 11 := by
  apply IsCoprime.symm
  apply ((show Prime (11:ℤ) by norm_num).coprime_iff_not_dvd).mpr
  intro h
  have q := (j_mod t 11).trans (Int.modEq_zero_iff_dvd.mpr h)
  have hl : 0 ≤ t%11 := by omega
  have hu : t%11 < 11 := by omega
  interval_cases t%11 <;> norm_num [Int.ModEq, j, f] at q

structure Four (n : ℤ) (A B C D : Eis) : Prop where
  pA : ∃ y, Product n y 1 A
  pB : ∃ y, Product n y 1 B
  pC : ∃ y, Product n y 1 C
  pD : ∃ y, Product n y 1 D
  ab : IsCoprime A.norm B.norm
  ac : IsCoprime A.norm C.norm
  ad : IsCoprime A.norm D.norm
  bc : IsCoprime B.norm C.norm
  bd : IsCoprime B.norm D.norm
  cd : IsCoprime C.norm D.norm

theorem four_aux (t : ℤ) (ht : t%7<5) :
    Four (-9*t) (C₁ t) (-(C₁ (-t))) (C₂ t) (C₃ t) := by
  have pb := negate (nine (-t))
  rw [show -(-9 * -t) = -9*t by ring] at pb
  refine ⟨⟨_,nine t⟩,⟨_,pb⟩,⟨_,two t⟩,⟨_,three t⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [QuadraticAlgebra.norm_neg,(norms t).1,(norms (-t)).1,
    (norms t).2.1,(norms t).2.2]
  · exact coeff (f_two t) (t+1) (1-t) (by unfold f; ring)
  · exact coeff (f_two t) (t^3-t^2+t+1) (1-t) (by unfold f g; ring)
  · exact (coeff ((j_two t).mul_right (j_seven t ht)) (2*t+1)
      (-2*t^5-5*t^4-8*t^3+t^2+12*t+13) (by unfold j f; ring)).symm
  · exact coeff (f_two (-t)) (t^2-2*t+3) (-1) (by unfold f g; ring)
  · exact coeff (f_two (-t)) (t^4+t^2-4*t+3) (-1) (by unfold f j; ring)
  · exact (coeff ((j_two t).mul_right (j_eleven t)) (19*t^3-19*t^2+31*t+31)
      (-19*t^5-19*t^4-31*t^3+59*t^2+9*t-9) (by unfold j g; ring)).symm

theorem Four.neg {n : ℤ} {A B C D : Eis} (h : Four n A B C D) : Four (-n) (-A) (-B) (-C) (-D) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | obtain ⟨y,hy⟩ := h.pA; exact ⟨-y,negate hy⟩
    | obtain ⟨y,hy⟩ := h.pB; exact ⟨-y,negate hy⟩
    | obtain ⟨y,hy⟩ := h.pC; exact ⟨-y,negate hy⟩
    | obtain ⟨y,hy⟩ := h.pD; exact ⟨-y,negate hy⟩
    | simpa using h.ab
    | simpa using h.ac
    | simpa using h.ad
    | simpa using h.bc
    | simpa using h.bd
    | simpa using h.cd

theorem four (t : ℤ) : ∃ A B C D : Eis, Four (-9*t) A B C D := by
  by_cases ht : t%7<5
  · exact ⟨_,_,_,_,four_aux t ht⟩
  · have h := (four_aux (-t) (by omega)).neg
    rw [show -(-9 * -t) = -9*t by ring] at h
    exact ⟨_,_,_,_,h⟩

#print axioms cyclic_form
#print axioms norms
#print axioms two
#print axioms three
#print axioms negate
#print axioms four_aux
#print axioms Four.neg
#print axioms four

end ThreeCubesResearch.ID.Hesse

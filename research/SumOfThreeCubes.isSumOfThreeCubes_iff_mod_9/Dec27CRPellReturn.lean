import Mathlib.Tactic

/-! Marked pair sums from the discriminant-square slice at multiples
    of three. -/
namespace ThreeCubesResearch.CRPellReturn
variable {m A Y Q d u v : ℤ}

theorem duplicate (ha : 3*A=v*(4*u^3+v^3)) (hy : 3*Y=u*(u^3-2*v^3))
    (hq : 9*Q=2*u^6+10*u^3*v^3-v^6) :
    4*Y^3+A^3=3*Q^2 := by
  apply mul_left_cancel₀ (show (27:ℤ)≠0 by decide)
  rw [show 27*(4*Y^3+A^3)=4*(3*Y)^3+(3*A)^3 by ring,
    show 27*(3*Q^2)=(9*Q)^2 by ring,hy,ha,hq]
  ring

theorem close (h : 4*Y^3+A^3=3*Q^2) (e : A*d^2+(m*Q)^2=4)
    (par : 2∣m*A+d) :
    ∃ x z : ℤ, x+z=m*A ∧ x-z=d ∧ x^3+(m*Y)^3+z^3=3*m := by
  obtain ⟨x,hx⟩ := par
  refine ⟨x,m*A-x,by ring,by linear_combination -hx,?_⟩
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  linear_combination m^3*h+3*m*e+3*m*A*(m*A-d-2*x)*hx

theorem inverse {x z : ℤ} (pm : m≠0) (ha : x+z=m*A)
    (h : 4*Y^3+A^3=3*Q^2) (eq : x^3+(m*Y)^3+z^3=3*m) :
    A*(x-z)^2+(m*Q)^2=4 := by
  apply mul_left_cancel₀ (show 3*m≠0 by exact mul_ne_zero (by decide) pm)
  linear_combination 4*eq-m^3*h-
    ((x+z)^2+(x+z)*(m*A)+(m*A)^2+3*(x-z)^2)*ha

private theorem mod_four (a b c : ℤ) (h : a^3≡3*b^2 [ZMOD ((4:ℕ):ℤ)])
    (e : a*c^2≡1 [ZMOD ((4:ℕ):ℤ)]) : False := by
  have f : ∀ a b c : ZMod 4, a^3=3*b^2 → a*c^2=1 → False := by decide +kernel
  rw [←ZMod.intCast_eq_intCast_iff] at h e
  push_cast at h e
  exact f _ _ _ h e

theorem dyadic (pm : 4∣m) (h : 4*Y^3+A^3=3*Q^2) (par : 2∣d)
    (e : A*d^2+(m*Q)^2=4) : False := by
  obtain ⟨a,ha⟩ := pm
  obtain ⟨c,hc⟩ := par
  subst m
  subst d
  apply mod_four A Q c
  · rw [Int.modEq_iff_dvd]
    exact ⟨Y^3,by linear_combination -h⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨a^2*Q^2,?_⟩
    apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
    linear_combination -e


theorem ramified (pm : 3∣m) (h : 4*Y^3+A^3=3*Q^2)
    (e : A*d^2+(m*Q)^2=4) : False := by
  obtain ⟨a,ha⟩ := pm
  subst m
  have r : ∀ a y q : ZMod 9, 4*y^3+a^3=3*q^2 → a=1 ∨ a=4 ∨ a=7 → False := by
    decide +kernel
  have b : ∀ a c : ZMod 9, a*c^2=4 → a=1 ∨ a=4 ∨ a=7 := by decide +kernel
  have s := congrArg (fun t : ℤ => (t : ZMod 9)) h
  have t := congrArg (fun t : ℤ => (t : ZMod 9)) e
  push_cast at s t
  apply r _ _ _ s
  apply b _ (d : ZMod 9)
  rw [mul_pow,mul_pow,show (3:ZMod 9)^2=0 by decide,zero_mul,zero_mul,add_zero] at t
  exact t

#print axioms ramified
#print axioms duplicate
#print axioms close
#print axioms inverse
#print axioms dyadic
end ThreeCubesResearch.CRPellReturn

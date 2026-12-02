import LocalSolutions
import Mathlib

/-! At a prime divisor of a reduced denominator away from 3, an integral
local target point can be chosen off the old point's tangent plane modulo p. -/
namespace ThreeCubesResearch.OldDenominatorLocalPoints
open SumOfThreeCubes
variable {K : Type*} [Field K]

def hit (a b c t : K) := ∃ x y z : K, x^3+y^3+z^3=t ∧ a^2*x+b^2*y+c^2*z≠0

private theorem swap12 {a b c t : K} (h : hit b a c t) : hit a b c t := by
  obtain ⟨x,y,z,e,ne⟩ := h
  exact ⟨y,x,z,by linear_combination e,by simpa [add_comm,add_left_comm,add_assoc] using ne⟩

private theorem swap13 {a b c t : K} (h : hit c b a t) : hit a b c t := by
  obtain ⟨x,y,z,e,ne⟩ := h
  exact ⟨z,y,x,by linear_combination e,by simpa [add_comm,add_left_comm,add_assoc] using ne⟩

private theorem zero {a b c : K} (ch : (3:K)≠0) (prim : a≠0 ∨ b≠0 ∨ c≠0)
    (old : a^3+b^3+c^3=0) : hit a b c 0 := by
  by_cases ab : a^2=b^2
  · by_cases ac : a^2=c^2
    · have bs : b=a ∨ b= -a := sq_eq_sq_iff_eq_or_eq_neg.mp ab.symm
      have cs : c=a ∨ c= -a := sq_eq_sq_iff_eq_or_eq_neg.mp ac.symm
      rcases bs with h | h <;> rcases cs with j | j <;> rw [h,j] at old prim
      all_goals
        have an : a≠0 := by rintro rfl;simp at prim
        have nn := pow_ne_zero 3 an
        first
        | exact False.elim (mul_ne_zero ch nn (by linear_combination old))
        | exact False.elim (nn (by linear_combination old))
        | exact False.elim (nn (by linear_combination -old))
    · exact ⟨1,0,-1,by ring,by simpa [sub_eq_add_neg] using sub_ne_zero.mpr ac⟩
  · exact ⟨1,-1,0,by ring,by simpa [sub_eq_add_neg] using sub_ne_zero.mpr ab⟩

private theorem nonzero_first [Finite K] {a b c t : K} (an : a≠0) (tn : t≠0)
    (repr : IsSumOfThreeCubes t) : hit a b c t := by
  by_cases inj : Function.Injective (fun x : K => x^3)
  · obtain ⟨x,hx⟩ := (Finite.injective_iff_surjective.mp inj) t
    have xn : x≠0 := by rintro rfl;exact tn (by simpa using hx.symm)
    exact ⟨x,0,0,by simpa using hx,by simpa using mul_ne_zero (pow_ne_zero 2 an) xn⟩
  · simp only [Function.Injective,not_forall] at inj
    obtain ⟨i,j,bad⟩ := inj
    push Not at bad
    obtain ⟨eq,ne⟩ := bad
    have jn : j≠0 := by
      rintro rfl
      have iz : i=0 := by simpa using eq
      exact ne iz
    let w := i/j
    have wn : w≠1 := by intro e;exact ne ((div_eq_one_iff_eq jn).mp e)
    have cube : w^3=1 := by dsimp [w];rw [div_pow,eq,div_self (pow_ne_zero _ jn)]
    have good (x y z : K) (xn : x≠0) (e : x^3+y^3+z^3=t) : hit a b c t := by
      by_cases dot : a^2*x+b^2*y+c^2*z=0
      · refine ⟨w*x,y,z,by rw [mul_pow,cube,one_mul,e],?_⟩
        intro other
        exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr wn) (pow_ne_zero 2 an)) xn)
          (by linear_combination other-dot)
      · exact ⟨x,y,z,e,dot⟩
    obtain ⟨x,y,z,e⟩ := repr
    by_cases x0 : x=0
    · by_cases y0 : y=0
      · have zn : z≠0 := by rintro rfl;apply tn;simpa [x0,y0] using e
        exact good z y x zn (by linear_combination -e)
      · exact good y x z y0 (by linear_combination -e)
    · exact good x y z x0 e.symm

theorem finite_field [Finite K] {a b c t : K} (ch : (3:K)≠0)
    (prim : a≠0 ∨ b≠0 ∨ c≠0) (old : a^3+b^3+c^3=0)
    (repr : IsSumOfThreeCubes t) : hit a b c t := by
  by_cases tn : t=0
  · exact tn ▸ zero ch prim old
  rcases prim with ha | hb | hc
  · exact nonzero_first ha tn repr
  · exact swap12 (nonzero_first hb tn repr)
  · exact swap13 (nonzero_first hc tn repr)

theorem admissible {p : ℕ} [Fact p.Prime] (ch : (3:ZMod p)≠0) (n : ℤ)
    (ad : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (a b c : ZMod p)
    (prim : a≠0 ∨ b≠0 ∨ c≠0) (old : a^3+b^3+c^3=0) : hit a b c (n:ZMod p) :=
  finite_field ch prim old ((LocalSolutions.finite_iff n).mpr ad p (Fact.out : p.Prime).ne_zero)

#print axioms finite_field
#print axioms admissible
end ThreeCubesResearch.OldDenominatorLocalPoints

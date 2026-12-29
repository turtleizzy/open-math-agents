import Dec29BallNormPermute
import Dec29BallNormDimension

/-! Extracting both coefficients from equality of the products of pair sums on a thickened plane. -/
namespace ThreeCubesResearch.BallNorm

open Polynomial
section
variable {R : Type*} [CommRing R]

def prod (p q s : R) := p^3-s*p^2+p*s^2-p*q^2

theorem test {s d c u q : R} (h3 : (3:R)=0) (hd : d^2=1)
    (h : ∀ p, prod (p+c) (d*q+u) s = prod p q s) :
    s*c+d*u*q-u^2=0 := by
  have h1 := h 1
  have h0 := h 0
  unfold prod at h1 h0
  linear_combination h1 - h0 + q^2*hd - (c+c^2-s*c-d*u*q)*h3

theorem tests {s d a b u : R} (h3 : (3:R)=0) (hd : d^2=1)
    (h : ∀ p q, prod (p+(a+b*q)) (d*q+u) s = prod p q s) :
    s*b+d*u=0 ∧ s*a-u^2=0 := by
  have hh (q : R) := test h3 hd (fun p => h p q)
  exact ⟨by linear_combination hh 1 - hh 0, by linear_combination hh 0⟩

end

variable {K R : Type*} [Field K] [CommRing R]

theorem compare {a b c e f u v d : K} {π : K[X] →+* R}
    (h3 : (3:R)=0) (hd : d^2=1)
    (hπ : ∀ x, π x=0 → X^3-1 ∣ x)
    (h : ∀ p q, prod
       (p+(π (C a+C b*X+C c*X^2)+π (C e+C f*X)*q))
       (π (C d)*q+π (C u+C v*X)) (π X) = prod p q (π X)) :
    u=0 ∧ e= -d*v ∧ f=0 ∧ a=0 ∧ b=v^2 ∧ c=0 := by
  have hdp : π (C d)^2=1 := by rw [← map_pow,← map_pow,hd,map_one,map_one]
  have hd' : d≠0 := fun he => by simp [he] at hd
  obtain ⟨h1,h0⟩ := tests h3 hdp h
  apply recover hd' <;> apply hπ
  · rw [map_add,map_mul,map_mul]
    exact h1
  rw [map_sub,map_mul,map_pow]
  exact h0

#print axioms test
#print axioms tests
#print axioms compare

end ThreeCubesResearch.BallNorm

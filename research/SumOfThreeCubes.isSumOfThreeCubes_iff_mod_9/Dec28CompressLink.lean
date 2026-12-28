import Dec28CompressPrime

/-! A second allocation of factors in the same four-cube identity. -/
namespace ThreeCubesResearch.Compress

open SumOfThreeCubes

/-- The input is (-C,-C,P,Q) and the output is (R-C,-R-C,Z). -/
structure Link (P Q C R Z : ℤ) : Prop where
  contact : Q^2*Z=P^3+Q^3
  correction : 6*C*R^2=Z^3-(P^3+Q^3)

variable {P Q C R Z a b j t : ℤ}

def level (P Q C : ℤ) := P^3+Q^3-2*C^3

theorem Link.output (h : Link P Q C R Z) :
    level P Q C=(R-C)^3+(-R-C)^3+Z^3 := by
  unfold level
  linear_combination h.correction

theorem Link.solve (h : Link P Q C R Z) : IsSumOfThreeCubes (level P Q C) :=
  ⟨_,_,_,h.output⟩

theorem old_link (e : 6*C=A a b j) :
    Link (b*v a b j) b C (D a b j) (z a b j) := by
  constructor
  · unfold z L
    ring
  rw [e,←link]
  unfold L
  ring

def F (a b : ℤ) := (6*a)^3+b^3
def G (a b : ℤ) := F a b+b^3
def center (a b : ℤ) := 4*a^3*G a b
def gap (a b t : ℤ) := 3*F a b^2*t^3
def out (a b t : ℤ) := F a b^2*t^2
def first (a b t : ℤ) := 6*a*b^2*F a b*t^2
def second (a b t : ℤ) := b^3*F a b*t^2

theorem factor_alt (a b : ℤ) :
    F a b^2-b^6=216*a^3*G a b := by unfold G F;ring

theorem pair_alt (a b t : ℤ) :
    first a b t^3+second a b t^3=F a b^4*b^6*t^6 := by
  unfold first second
  have h : (6*a)^3+b^3=F a b := rfl
  linear_combination F a b^3*b^6*t^6*h

theorem new_link (a b t : ℤ) :
    Link (first a b t) (second a b t) (center a b) (gap a b t) (out a b t) := by
  constructor
  · rw [pair_alt]
    unfold second out
    ring
  rw [pair_alt]
  unfold center gap out
  linear_combination -F a b^4*t^6*factor_alt a b

theorem alternative (a b t : ℤ) :
    IsSumOfThreeCubes (F a b^4*b^6*t^6-2*center a b^3) := by
  rw [←pair_alt]
  exact (new_link a b t).solve

#print axioms alternative

end ThreeCubesResearch.Compress

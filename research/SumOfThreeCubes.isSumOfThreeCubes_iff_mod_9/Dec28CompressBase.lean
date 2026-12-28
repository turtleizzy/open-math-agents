import Dec28BinaryCover

/-! Compress a four-cube identity with two equal terms to an exact triple. -/
namespace ThreeCubesResearch.Compress

open SumOfThreeCubes

def v (a b j : ℤ) := a*b*j^2
def L (a b j : ℤ) := 1+v a b j ^ 3
def A (a b j : ℤ) := a*L a b j*(L a b j+1)
def D (a b j : ℤ) := a*b^3*j^3
def z (a b j : ℤ) := b*L a b j
def value (a b j c : ℤ) := b^3*L a b j-2*c^3
def scaled (a b j : ℤ) := 108*b^3*L a b j-A a b j^3

variable {a b j c n : ℤ}

theorem four (a b j c : ℤ) :
    value a b j c = (-c)^3+(-c)^3+(b*v a b j)^3+b^3 := by
  unfold value L
  ring

theorem link (a b j : ℤ) :
    z a b j^3-b^3*L a b j = A a b j * D a b j ^ 2 := by
  unfold z A
  have h : L a b j^3-L a b j =
      v a b j^3 * L a b j * (L a b j+1) := by
    unfold L
    ring
  rw [mul_pow,←mul_sub,h]
  unfold v D
  ring

theorem three (h : 6*c=A a b j) :
    value a b j c=(D a b j-c)^3+(-D a b j-c)^3+z a b j^3 := by
  unfold value
  linear_combination -(link a b j) + D a b j ^ 2*h

theorem solve (h : 6*c=A a b j) : IsSumOfThreeCubes (value a b j c) :=
  ⟨_,_,_,three h⟩

theorem normalize (h : 6*c=A a b j) : scaled a b j=108*value a b j c := by
  rw [scaled,←h,value]
  ring

theorem normalize_zero (b c : ℤ) : scaled (3*c) b 0=108*(b^3-2*c^3) := by
  simp [scaled,A,L,v]
  ring

#print axioms three
#print axioms solve

end ThreeCubesResearch.Compress

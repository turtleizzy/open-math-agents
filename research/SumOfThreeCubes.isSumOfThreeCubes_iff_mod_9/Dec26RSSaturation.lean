import Dec26GCMatrix
import Mathlib.NumberTheory.FLT.Three

/-! Polynomial identities in the matrix saturation, and the rank-three
obstruction at any scaled input with all three numerator coprimalities. -/
namespace ThreeCubesResearch.RaySufficiency.Saturation
open Dec26GCMatrix Matrix

private theorem remaining_pair {x y a b : ℤ}
    (hs : a+b ≠ 0) (hf : x^3+y^3=a^3+b^3)
    (hd : (x-a)^3+(y-b)^3=0) :
    (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  have h : x-a = -(y-b) := (show Odd 3 by decide).pow_injective (by linear_combination hd)
  have he : y = a+b-x := by omega
  rw [he] at hf
  have hz : 3*(a+b)*((x-a)*(x-b)) = 0 := by linear_combination hf
  have hp := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide) hs)
  rcases mul_eq_zero.mp hp with hxa|hxb
  · left
    omega
  · right
    omega

/-- On one homogeneous level, with no vanishing pair sum, a singular
difference forces equality or just a transposition. -/
theorem singular_difference {x y z a b c : ℤ}
    (hab : a+b ≠ 0) (hac : a+c ≠ 0) (hbc : b+c ≠ 0)
    (hf : x^3+y^3+z^3 = a^3+b^3+c^3)
    (hs : (M x y z-M a b c).det = 0) :
    (x=a ∧ y=b ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
    (x=c ∧ y=b ∧ z=a) ∨ (x=b ∧ y=a ∧ z=c) := by
  have eq : M x y z-M a b c = M (x-a) (y-b) (z-c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> ring
  rw [eq,determinant] at hs
  by_cases hx : x-a=0
  · have e := sub_eq_zero.mp hx
    subst x
    have hp := remaining_pair (x:=y) (y:=z) hbc (by linear_combination hf)
      (by linear_combination hs)
    omega
  by_cases hy : y-b=0
  · have e := sub_eq_zero.mp hy
    subst y
    have hp := remaining_pair (x:=x) (y:=z) hac (by linear_combination hf)
      (by linear_combination hs)
    omega
  have hz : z-c=0 := by
    by_contra ne
    exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree)
      (x-a) (y-b) (-(z-c)) hx hy (neg_ne_zero.mpr ne) (by linear_combination hs)
  have e := sub_eq_zero.mp hz
  subst z
  have hp := remaining_pair (x:=x) (y:=y) hab (by linear_combination hf)
    (by linear_combination hs)
  omega

theorem rank_three {x y z d : ℤ} (a b c : ℤ)
    (hx : ¬d ∣ x) (hy : ¬d ∣ y) (hz : ¬d ∣ z) :
    (M x y z - d • M a b c).det ≠ 0 := by
  have eq : M x y z - d • M a b c = M (x-d*a) (y-d*b) (z-d*c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M] <;> ring
  rw [eq,determinant]
  intro h
  have nx : x-d*a ≠ 0 := fun e => hx ⟨a,sub_eq_zero.mp e⟩
  have ny : y-d*b ≠ 0 := fun e => hy ⟨b,sub_eq_zero.mp e⟩
  have nz : z-d*c ≠ 0 := fun e => hz ⟨c,sub_eq_zero.mp e⟩
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree)
    (x-d*a) (y-d*b) (-(z-d*c)) nx ny (neg_ne_zero.mpr nz) (by linear_combination h)

section
variable {R : Type*} [CommRing R]

abbrev MatR (R : Type*) := Matrix (Fin 3) (Fin 3) R

def net (x y z : R) : MatR R :=
  !![0,y,x-y+z; -x-y+z,-y+z,-y-z; -z,-x,y-z]

def rowMap (R : Type*) [CommRing R] : MatR R := !![0,0,1; -1,-1,0; 1,-1,1]
def colMap (R : Type*) [CommRing R] : MatR R := !![0,1,-1; 1,0,1; 0,-1,-1]

def pairNorm (p x y z : R) : R := p^2+p*z+z^2-(x^2-x*y+y^2)
def planeNorm (p x y z : R) : R := (p-z)^2+(p-z)*(x+y)+(x+y)^2

theorem pair_factor (p x y z : R) (h : p^3=x^3+y^3+z^3) :
    (p-z)*pairNorm p x y z = (x+y+z-p)*(x^2-x*y+y^2) := by
  unfold pairNorm
  linear_combination h

set_option maxHeartbeats 1400000 in
theorem outer_product_entries (p x y z : R) :
    -(rowMap R * (net x y z ^2 + p • net x y z + p^2 • (1 : MatR R)) * colMap R) =
    !![p*x+y*z, pairNorm p x z y, planeNorm p x y z;
       pairNorm p x y z, planeNorm p y z x, 3*(p*y+x*z);
       planeNorm p x z y, 3*(p*z+x*y), 3*pairNorm p y z x] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, pow_two, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    simp [rowMap, colMap, net, pairNorm, planeNorm] <;> ring

end

#print axioms rank_three
#print axioms singular_difference
#print axioms pair_factor
#print axioms outer_product_entries
end ThreeCubesResearch.RaySufficiency.Saturation

import Mathlib

/-! Explicit integral Eisenstein-norm residuals on the thirds-coordinate fibration. -/

namespace ThreeCubesResearch.UniformNormSlices

variable {R : Type*} [CommRing R]

def norm (x y : R) := x^2-x*y+y^2

def mid (h a : R) := 2*a + h^2+h+1

def third (n h a : R) := norm a (mid h a)+n*(2*h+1)

def constCoord (n h a : R) :=
  let A := mid h a
  let b := h+1
  a^3-3*a*A^2+A^3+n*(b^3-3*b+1)+n^2-3*n*(a*b-A)

def omegaCoord (n h a : R) :=
  let A := mid h a
  let b := h+1
  3*a^2*A-3*a*A^2+n*(3*b^2-3*b)-3*n*(a+A*b-A)

/-- An identity before specialization to integer parameters. -/
theorem norm_identity (n h a : R) (cond : n=h^3-3*a) :
    norm (constCoord n h a) (omegaCoord n h a)=(third n h a)^3+n := by
  subst n
  simp only [norm,constCoord,omegaCoord,third,mid]
  ring

theorem divisible_three (n k : ℤ) : 3∣(n+3*k)^3-n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  rw [show (3:ZMod 3)=0 by decide]
  have e : ∀ x : ZMod 3,x^3=x := by decide
  simp [e]

/-- An explicit integral norm for every integer target and parameter k. -/
theorem explicit_norm (n k : ℤ) :
    let h := n+3*k
    let a := (h^3-n)/3
    norm (constCoord n h a) (omegaCoord n h a)=(third n h a)^3+n := by
  dsimp
  apply norm_identity
  have hd := Int.ediv_mul_cancel (divisible_three n k)
  linarith

private theorem local_nine : ∀ h a : ZMod 9,
    let n:=h^3-3*a
    let M:=(third n h a)^3+n
    (((n=0 ∨ n=1 ∨ n=2) → M=1) ∧
     ((n=3 ∨ n=4 ∨ n=5) → M=4) ∧
     ((n=6 ∨ n=7 ∨ n=8) → M=7)) := by decide

theorem residue_nine (n h a : ℤ) (cond : n=h^3-3*a) :
    let N := (n:ZMod 9)
    let M := (((third n h a)^3+n:ℤ):ZMod 9)
    (((N=0 ∨ N=1 ∨ N=2) → M=1) ∧ ((N=3 ∨ N=4 ∨ N=5) → M=4) ∧
     ((N=6 ∨ N=7 ∨ N=8) → M=7)) := by
  subst n
  simpa [third,mid,norm] using local_nine (h:ZMod 9) (a:ZMod 9)

#print axioms norm_identity
#print axioms explicit_norm
#print axioms residue_nine

end ThreeCubesResearch.UniformNormSlices

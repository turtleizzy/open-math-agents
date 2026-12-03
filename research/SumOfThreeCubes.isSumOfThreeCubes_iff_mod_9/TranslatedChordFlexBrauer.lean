import TranslatedChordBrauer

/-! Arithmetic for the three rational flexes in the direction (1,27,-28). -/
namespace ThreeCubesResearch.TranslatedChordFlexBrauer
open TranslatedChordLevels (cubes)

def B {R : Type*} [CommRing R] (x y z : R) : R := x+27^2*y+28^2*z
def q {R : Type*} [CommRing R] (x y z h : R) : R :=
  -756*h^2+B x y z*h+(x^2+27*y^2-28*z^2)

theorem offset_expansion {R : Type*} [CommRing R] (x y z h : R) :
    cubes (x+h) (y+27*h) (z-28*h)-cubes x y z=3*h*q x y z h := by
  unfold cubes q B
  ring

theorem flex_offsets {R : Type*} [CommRing R] (h : R) :
    q 0 1 (-1) h= -(27*h+1)*(28*h+1) := by unfold q B; ring

theorem cyclic_section {R : Type*} [CommRing R] (t h : R) :
    q t (t+h) (t+28*h) h=0 ∧
    cubes t (t+h) (t+28*h)=3*t^3+87*t^2*h+2355*t*h^2+21953*h^3 := by
  unfold cubes q B
  constructor <;> ring

theorem hessian_content :
    Nat.gcd (87^2-3*3*2355 : ℤ).natAbs
      (Nat.gcd (87*2355-9*3*21953 : ℤ).natAbs (2355^2-3*87*21953 : ℤ).natAbs)=18 := by
  decide +kernel

theorem five_and_seven :
    (∀ n : ZMod 5, ∃ x y z h : ZMod 5, cubes x y z=n ∧ (x≠0 ∨ y≠0 ∨ z≠0) ∧
      q x y z h=0 ∧ B x y z-1512*h≠0) ∧
    (∀ n : ZMod 7, ∃ x y z : ZMod 7, cubes x y z=n ∧ B x y z≠0) := by
  decide +kernel

/-- Data (target representative, terminal coordinates, scale, primitive Eisenstein pair,
the root of its norm prime, and the wild symbol index). -/
def wildSeeds : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (2,-1,0,-1,1,-1,0,0,0), (2,-1,-1,0,1,-1,-1,0,1), (2,0,-1,-1,1,0,-1,0,2),
  (3,-1,-1,-1,1,-1,-1,0,0), (3,-4,-1,2,1,-4,-1,9,2), (3,-4,2,-1,2,-2,1,2,1),
  (6,-1,2,-1,1,-1,2,4,0), (6,-1,-1,2,1,-1,-1,0,1), (6,-2,1,1,1,-2,1,2,2),
  (12,-2,1,-2,1,-2,1,2,0), (12,-2,-2,1,2,-1,-1,0,2), (12,-1,2,2,1,-1,2,4,1)]

theorem wild_seed_equations : wildSeeds.all (fun (n,x,y,z,d,a,b,w,k) =>
    let l := a^2-a*b+b^2
    let s := if n%3=0 then 3 else 1
    let e₂ : ℤ := if n%4=0 then 2 else if n%2=0 then 1 else 0
    let χ₂ : ℤ := if b%2=0 then 0 else if a%2=0 then 1 else 2
    let χₗ := (-k-e₂*χ₂)%3
    decide (x=d*a ∧ y=d*b ∧ d≠0 ∧ (a%2≠0 ∨ b%2≠0) ∧ B x y z%3≠0 ∧
      (cubes x y z%(9*s)=n%(9*s) ∨ cubes x y z%(9*s)=(-n)%(9*s)) ∧
      ((l=1 ∧ χₗ=0) ∨ ((l=7 ∨ l=13) ∧ (a+b*w)%l=0 ∧ (w^2+w+1)%l=0 ∧
        (n^((l-1)/3).toNat*w^χₗ.toNat)%l=1)))) = true := by decide +kernel

theorem all_wild_indices : [2,3,6,12].all (fun n : ℤ =>
    [0,1,2].all (fun k : ℤ => wildSeeds.any (fun r => r.1 == n && r.2.2.2.2.2.2.2.2 == k))) =
    true := by decide +kernel

#print axioms offset_expansion
#print axioms flex_offsets
#print axioms cyclic_section
#print axioms hessian_content
#print axioms five_and_seven
#print axioms wild_seed_equations
#print axioms all_wild_indices
end ThreeCubesResearch.TranslatedChordFlexBrauer

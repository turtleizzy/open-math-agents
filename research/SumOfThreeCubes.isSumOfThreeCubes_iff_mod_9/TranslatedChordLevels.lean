import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebraic charts and local arithmetic for chords with prescribed
coprime denominators at prime multiples of every admissible level. -/
namespace ThreeCubesResearch.TranslatedChordLevels

def cubes {R : Type*} [CommSemiring R] (x y z : R) : R := x^3+y^3+z^3

def primeForm {R : Type*} [CommRing R] (v w : R) : R :=
  3352*v^3+6456*v^2*w+32274*v*w^2+33219*w^3

/-- An integral terminal and both other rational intersections are explicit
on a single plane. -/
theorem prime_plane (v w : ℚ) :
    let x := 13*v+45*w
    let y := 19*v-9*w
    let z := 10*v+21*w
    let h := 3*w/4
    let j := (1898*v+1317*w)/2883
    cubes x y z=3*primeForm v w ∧
    cubes (x+3*h) (y+13*h) (z-52*h)=3*primeForm v w ∧
    cubes (x+3*j) (y+13*j) (z-52*j)=3*primeForm v w := by
  dsimp [cubes,primeForm]
  constructor
  · ring
  constructor <;> ring

theorem prime_no_root_five : ∀ x y : ZMod 5, primeForm x y=0 → x=0 ∧ y=0 := by
  decide +kernel
theorem prime_five_seven :
    (∀ a : ZMod 5, ∃ x y : ZMod 5, primeForm x y=a) ∧
    (∀ a : ZMod 7, ∃ x y : ZMod 7, primeForm x y=a) := by decide +kernel
theorem prime_denominator_conditions :
    (∀ v w : ZMod 2, primeForm v w≠0 → w≠0) ∧
    (∀ v w : ZMod 3, primeForm v w≠0 → 1898*v+1317*w≠0) ∧
    (∀ v w : ZMod 31, primeForm v w≠0 → 1898*v+1317*w≠0) := by decide +kernel

def A {R : Type*} [CommRing R] (x y z : R) : R := 76*x^2+81*y^2-112*z^2
def B {R : Type*} [CommRing R] (x y z : R) : R := 76^2*x+81^2*y+112^2*z
def quad {R : Type*} [CommRing R] (x y z h : R) : R :=
  -144837*h^2+B x y z*h+A x y z
def delta {R : Type*} [CommRing R] (x y z : R) : R :=
  (B x y z)^2+4*144837*A x y z

theorem level_difference {R : Type*} [CommRing R] (x y z h : R) :
    cubes (x+76*h) (y+81*h) (z-112*h) - cubes x y z = 3*h*quad x y z h := by
  unfold cubes quad A B
  ring

theorem other_root (x y z h : ℚ) :
    quad x y z ((B x y z)/144837-h) = quad x y z h := by
  unfold quad
  ring

theorem helper_plane {R : Type*} [CommRing R] (v w : R) :
    let x := 3*v-179*w
    let y := 2*v-446*w
    let z := 3*v+474*w
    quad x y z (8*w)=0 ∧ cubes x y z=
      62*v^3+2613*v^2*w+3503949*v*w^2+12044549*w^3 := by
  dsimp [quad,cubes,A,B]
  constructor <;> ring

def hessianGcd (a b c d : ℤ) : ℕ :=
  Nat.gcd (b*b-3*a*c).natAbs (Nat.gcd (b*c-9*a*d).natAbs (c*c-3*b*d).natAbs)

theorem hessian_contents :
    hessianGcd 3352 6456 32274 33219=36 ∧ hessianGcd 62 2613 3503949 12044549=315 := by decide

theorem dyadic :
    [(-1,-2,0,-9),(-1,-2,-1,-10),(-3,-2,-1,-36),
      (-1,-2,1,-8),(-5,2,-3,-144),(1,2,7,352)].all
      (fun (x,y,z,n) => (cubes x y z == (n : ℤ)) && delta x y z%32 == 4) = true := by
  decide

theorem three : [(1,-1,0,0),(1,0,0,1),(1,0,1,2),(1,1,1,3)].all
    (fun (x,y,z,n) => (cubes x y z == (n : ℤ)) && B x y z%3 != 0) = true := by decide

abbrev Seed := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def seeds : List Seed :=
  [(5,1,1,0,0,1),(5,0,1,4,0,1),
   (7,1,1,0,0,1),(7,2,1,1,0,6),(7,0,1,5,0,5),(7,3,1,1,1,6),
   (11,1,1,0,0,1),(11,0,1,10,0,9),
   (13,1,1,0,0,3),(13,2,1,1,0,6),(13,0,1,4,0,3),(13,9,1,6,0,10),
   (17,9,1,2,0,8),(17,0,1,2,2,3),
   (19,2,1,1,0,15),(19,9,1,2,0,11),(19,8,1,4,0,3),(19,0,1,8,0,6),
   (23,1,1,0,0,14),(23,0,1,7,1,0),
   (29,1,1,0,0,5),(29,0,1,24,2,0),
   (31,1,1,0,0,15),(31,3,1,4,0,1),(31,9,1,19,0,3),(31,0,1,30,0,11),
   (37,9,1,2,0,8),(37,27,1,16,0,8),(37,30,1,17,0,4),(37,0,1,12,7,18),
   (41,1,1,0,0,3),(41,0,1,40,0,6),
   (43,2,1,1,0,12),(43,0,1,7,0,16),(43,40,1,8,0,1),(43,9,1,12,0,14),
   (47,1,1,0,0,6),(47,0,1,46,0,1),
   (53,1,1,0,0,5),(53,0,1,52,0,9),
   (59,2,1,1,0,16),(59,0,1,58,0,37),
   (61,9,1,2,0,34),(61,25,1,8,0,1),(61,59,1,9,0,45),(61,0,1,45,2,4),
   (67,65,1,4,0,8),(67,9,1,7,0,24),(67,60,1,9,0,59),(67,0,1,51,2,11),
   (71,2,1,1,0,8),(71,0,1,70,0,35),
   (73,2,1,1,0,22),(73,28,1,3,0,32),(73,65,1,4,0,20),(73,0,1,9,0,21),
   (79,2,1,1,0,8),(79,9,1,2,0,22),(79,65,1,4,0,17),(79,0,1,60,4,41),
   (83,1,1,0,0,2),(83,0,1,82,0,5)]

theorem seed_equations : seeds.all (fun (p,n,x,y,z,h) =>
    (x+y+z != 0) && decide (x<p ∧ y<p ∧ z<p) && cubes x y z%p == n &&
    quad (x:ℤ) y z h%(p:ℤ) == 0 && ((B (x:ℤ) y z-2*144837*h)%(p:ℤ) != 0)) = true := by
  decide +kernel

theorem every_small_residue : ∀ p : Fin 89, 5≤p.val → p.val.Prime →
    (List.range p.val).all (fun n => seeds.any (fun (q,v,_,_,_,_) =>
      q == p.val && (List.range p.val).any (fun a => a != 0 && (v*a^3)%p.val == n))) = true := by
  decide +kernel

/-- Norm in the split cubic-root algebra detects a shared flex tangent. -/
theorem flex_root_norm {K : Type*} [CommRing K] (x y z t : K) (ht : t^3=1)
    (root : x+y*t+z*t^2=0) : x^3+y^3+z^3-3*x*y*z=0 := by
  have t4 : t^4=t := by calc
    t^4=t*t^3 := by ring
    _=t := by rw [ht,mul_one]
  have h : (x+y*t+z*t^2)*((x^2-y*z)+(z^2-x*y)*t+(y^2-x*z)*t^2)
      =x^3+y^3+z^3-3*x*y*z := by
    ring_nf
    rw [ht,t4]
    ring
  simpa [root] using h.symm

def dualNorm (a b : ℤ) : ℤ :=
  let g : ℤ := -144837
  let x := g*b+a^3*b
  let y := 2*a^2*b^2
  let z := g*a+a*b^3
  x^3+y^3+z^3-3*x*y*z

theorem dual_norms :
    dualNorm 76 81=315110973853302387730515 ∧
    dualNorm 76 (-112)= -313661112094640910075840 ∧
    dualNorm 81 (-112)= -283636147365719626461165 := by decide

#print axioms flex_root_norm
#print axioms dual_norms
#print axioms prime_plane
#print axioms prime_no_root_five
#print axioms prime_five_seven
#print axioms prime_denominator_conditions
#print axioms level_difference
#print axioms other_root
#print axioms helper_plane
#print axioms hessian_contents
#print axioms dyadic
#print axioms three
#print axioms seed_equations
#print axioms every_small_residue
end ThreeCubesResearch.TranslatedChordLevels

import SeedCoefficients
import Mathlib.Data.Nat.Prime.Basic

/-! Finite arithmetic for the fifteen local endpoint choices in
prime_progressions_uniform.md. The computed directions are integral tangent
vectors. Unit classes modulo 9 are represented by their absolute signed residues. -/

namespace ThreeCubesResearch.ThreeAdicSpliceCertificate
open SeedCoefficients

private abbrev P := Fin 4 → ℤ

private def rows : ℕ → Fin 4 → List ℤ
  | 1 => family1
  | 2 => family2
  | 3 => family3
  | 6 => family6
  | _ => family12

private def strip : ℕ → ℤ → ℤ
  | 0, u => u
  | k+1, u => if u%3=0 then strip k (u/3) else u

private def norm : ℕ → P → P
  | 0, p => p
  | k+1, p => if p 0%3=0 ∧ p 1%3=0 ∧ p 2%3=0 ∧ p 3%3=0
               then norm k (fun i => p i/3) else p

private def seed (n : ℕ) (v : ℤ) : P×ℤ :=
  let r := rows n
  let a := fun i => (r i).foldl (fun (q : ℤ) c => q*(n*v^3)+c) 0
  (norm 64 ![a 0,a 1,a 2,v*a 3],(strip 64 ((r 0).getLastD 0))%9)

private def dot (n : ℕ) (p q : P) : ℤ :=
  p 0^2*q 0+p 1^2*q 1+p 2^2*q 2-n*p 3^2*q 3

private def square (s : P×ℤ) (b : ℤ := 1) : P×ℤ :=
  let p := s.1
  let u : P := ![-b*p 1^2-p 2^2,b*p 0^2,p 0^2,0]
  let f := dot 0 u u
  (norm 64 (fun i => f*p i-3*dot 0 u p*u i),s.2^7%9)

private def affine (n : ℕ) (s : P×ℤ) (v : ℤ) (rot : Bool) : P×ℤ :=
  let q := seed n v
  let t : P := if rot then ![q.1 1,q.1 2,q.1 0,q.1 3] else ![q.1 0,q.1 2,q.1 1,q.1 3]
  (norm 64 (fun i => dot n t s.1*s.1 i-dot n s.1 t*t i),(s.2*q.2)^2%9)

private def final (n : ℕ) (st : P×ℤ) (omitFirst : Bool) (u v : ℤ) : ℤ :=
  let p := st.1
  let h := if omitFirst then p 1+p 2 else p 0+p 2
  let gamma := (strip 64 h)*st.2^16
  let a := gamma*p 0%27
  let b := gamma*p 1%27
  let c := gamma*p 2%27
  let d := gamma*p 3%27
  let w : P := if a%3=0 then ![u*b^2,-u*a^2-v*c^2,v*b^2,0]
               else ![-u*b^2-v*c^2,u*a^2,v*a^2,0]
  let g : ℤ := if a%3≠0 ∧ b%3≠0 ∧ c%3≠0 then 3 else 1
  let raw := d*dot 0 w w
  if dot n p p=0 ∧ h≠0 ∧ (strip 64 h)%3≠0 ∧ st.2%3≠0 ∧ d%3≠0 ∧ raw%g=0 ∧
       a^2*w 0+b^2*w 1+c^2*w 2=0
  then min ((raw/g)%9) ((-(raw/g))%9) else 0

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private theorem seed_one :
    [final 1 (seed 1 1) true 1 1, final 1 (seed 1 1) false 1 1,
     final 1 (seed 1 4) false 1 1]=[2,1,4] := by decide +kernel

private theorem seed_two :
    [final 2 (seed 2 1) true 0 1, final 2 (seed 2 (-2)) true 0 1,
     final 2 (seed 2 (-2)) false 0 1]=[1,2,4] := by decide +kernel

private theorem seed_three :
    let p := seed 3 1
    [final 3 p true 1 1, final 3 (square p) true 1 1,
     final 3 (square (square p) 28) true 1 1]=[4,1,2] := by decide +kernel

private theorem seed_six :
    let p := seed 6 1
    [final 6 (affine 6 p (-97) false) false 1 1, final 6 (affine 6 p (-2) true) false 1 1,
     final 6 (affine 6 p 4 false) false 1 1]=[4,2,1] := by decide +kernel

private theorem seed_twelve :
    let p := seed 12 1
    [final 12 p true 1 1, final 12 (square p) true 1 1,
     final 12 (square (square p) 28) true 1 1]=[4,2,1] := by decide +kernel

/-- The five lists of units actually obtained at the specified endpoints. -/
def classes (j : ℕ) : List ℤ :=
  let p := seed j 1
  match j with
  | 1 => [final 1 p true 1 1, final 1 p false 1 1,final 1 (seed 1 4) false 1 1]
  | 2 => [final 2 p true 0 1, final 2 (seed 2 (-2)) true 0 1, final 2 (seed 2 (-2)) false 0 1]
  | 3 => [final 3 p true 1 1, final 3 (square p) true 1 1, final 3 (square (square p) 28) true 1 1]
  | 6 => [final 6 (affine 6 p (-97) false) false 1 1, final 6 (affine 6 p (-2) true) false 1 1,
          final 6 (affine 6 p 4 false) false 1 1]
  | _ => [final 12 p true 1 1, final 12 (square p) true 1 1,final 12 (square (square p) 28) true 1 1]

theorem covers {j : ℕ} (hj : j=1 ∨ j=2 ∨ j=3 ∨ j=6 ∨ j=12) :
    ∀ c : ℤ, c=1 ∨ c=2 ∨ c=4 → c∈classes j := by
  rcases hj with rfl|rfl|rfl|rfl|rfl
  all_goals intro c hc
  all_goals first
    | rw [show classes 1=[2,1,4] from seed_one]
    | rw [show classes 2=[1,2,4] from seed_two]
    | rw [show classes 3=[4,1,2] from seed_three]
    | rw [show classes 6=[4,2,1] from seed_six]
    | rw [show classes 12=[4,2,1] from seed_twelve]
  all_goals rcases hc with rfl|rfl|rfl <;> decide

/-- A reduced rational witness for the separate arithmetic check at modulus 63. -/
theorem example_prime :
    Nat.Prime 1579 ∧ 1579%63=4 ∧
    (2825:ℤ)^3+1025^3+(-106)^3=6*1579^3 ∧
    Nat.gcd 2825 1579=1 := by decide +kernel

#print axioms example_prime

#print axioms covers
end ThreeCubesResearch.ThreeAdicSpliceCertificate

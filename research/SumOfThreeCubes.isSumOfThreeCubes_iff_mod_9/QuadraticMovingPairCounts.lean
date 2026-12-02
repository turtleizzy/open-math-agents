import Mathlib.Tactic

/-! Counts for v³=t−a t³(1−t)³/108 in characteristic five.
Digits encode the basis 1,s,s²,s³ with s⁴=2.  The degree-two subfield
has basis 1,s². See quadratic_moving_pair.md for irreducibility and
the deduction from these counts to an odd Jacobian order. -/
namespace ThreeCubesResearch.QuadraticMovingPairCounts

private def pack (a b c d : Nat) :=
  a%5+5*(b%5+5*(c%5+5*(d%5)))

private def mul (u v : Nat) :=
  let a := u%5; let b := u/5%5; let c := u/25%5; let d := u/125%5
  let e := v%5; let f := v/5%5; let g := v/25%5; let h := v/125%5
  pack (a*e+2*(b*h+c*g+d*f)) (a*f+b*e+2*(c*h+d*g))
    (a*g+b*f+c*e+2*d*h) (a*h+b*g+c*f+d*e)

private def sub (u v : Nat) :=
  pack (u%5+5-v%5) (u/5%5+5-v/5%5) (u/25%5+5-v/25%5) (u/125%5+5-v/125%5)

private def cube (a : Nat) := mul (mul a a) a

private def sizePair (elts : List Nat) : Nat × Nat := Id.run do
  let mut roots := Array.replicate 625 0
  for u in elts do
    let w := cube u
    roots := roots.set! w (roots[w]!+1)
  -- The coefficient a/108 is 2 or 3 at a=1 or a=4.
  let mut n := roots[2]!
  let mut m := roots[3]!
  for t in elts do
    let a := cube (mul t (sub 1 t))
    n := n+roots[sub t (mul 2 a)]!
    m := m+roots[sub t (mul 3 a)]!
  return (n,m)

private def subfield : List Nat := (List.range 25).map (fun i => i%5+25*(i/5))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem counts_degree_two : sizePair subfield=(24,34) := by decide +kernel
theorem counts_degree_four : sizePair (List.range 625)=(564,574) := by decide +kernel

#print axioms counts_degree_two
#print axioms counts_degree_four
end ThreeCubesResearch.QuadraticMovingPairCounts

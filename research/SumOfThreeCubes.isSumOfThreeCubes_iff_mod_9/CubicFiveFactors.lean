module

namespace ThreeCubesResearch.CubicFiveFactors

/-! Elements of F₂₅ are u₀+u₁X, encoded as u₀+5u₁ with X² = 2+2X. -/

@[expose] public def plus (u v : Nat) : Nat :=
  (u%5+v%5)%5+5*((u/5+v/5)%5)

@[expose] public def times (u v : Nat) : Nat :=
  (u%5*(v%5)+2*(u/5)*(v/5))%5 +
  5*((u%5*(v/5)+u/5*(v%5)+2*(u/5)*(v/5))%5)

@[expose] public def pow (u : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => times (pow u k) u

@[expose] public def third (a b c u : Nat) : Nat :=
  plus (plus (times a (pow u 3)) (times b u)) c

@[expose] public def deriv (a b u : Nat) : Nat :=
  plus (times (times 3 a) (pow u 2)) b

@[expose] public def roots (a b c : Nat) : List Nat :=
  (List.range 25).filter fun u => pow (third a b c u) 3 == 4

@[expose] public def smooth (a b c : Nat) : Bool :=
  (roots a b c).all fun u => deriv a b u != 0

/-- Possible cubic factor with one root l in F₅ and two conjugate roots u,u⁵.
The derivative identity gives Q(u) = 3H(u)²H'(u)/((u-l)(u-u⁵)). -/
@[expose] public def cofactorCube (a b c : Nat) : Bool :=
  (roots a b c).any fun l => l < 5 && (roots a b c).any fun u =>
    let h := third a b c u
    let num := times (times 3 (pow h 2)) (deriv a b u)
    let den := times (plus u (times 4 l)) (plus u (times 4 (pow u 5)))
    5 ≤ h && pow num 8 == pow den 8 && (roots a b c).all fun r =>
      let m := times (times (plus r (times 4 l)) (plus r (times 4 u)))
        (plus r (times 4 (pow u 5)))
      m == 0 || pow m 8 == 1

public theorem mixed (a : Fin 4) (c : Fin 5) (hg : smooth (a.val+1) 1 c.val) :
    ((roots (a.val+1) 1 c.val).length=0 ∨ (roots (a.val+1) 1 c.val).length=9 ∨
     cofactorCube (a.val+1) 1 c.val) →
    (a.val+1=2 ∧ (c.val=0 ∨ c.val=3)) ∨ (a.val+1=4 ∧ c.val=4) := by
  revert a c
  decide +kernel

public theorem monomial (a : Fin 4) (c : Fin 5) (hg : smooth (a.val+1) 0 c.val) :
    cofactorCube (a.val+1) 0 c.val = false ∧
      (roots (a.val+1) 0 c.val).length ≠ 0 ∧
      ((roots (a.val+1) 0 c.val).length=9 → c.val=3) := by
  revert a c
  decide +kernel

#print axioms mixed
#print axioms monomial

end ThreeCubesResearch.CubicFiveFactors

import PolynomialFiberCheck
import SeedCoefficients

/-! Bivariate integer polynomial expressions for the secant of a lifted
rational section and Richmond's curve on the unit cubic. The same expressions
are evaluated in polynomial rings and in the finite-field checker. -/

namespace ThreeCubesResearch.SectionExpressions

open Polynomial PolynomialFiberCheck CubicPath

inductive Expr
  | int (z : ℤ)
  | u | v
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)

namespace Expr

instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance (n : ℕ) : OfNat Expr n := ⟨.int n⟩

def value {R : Type*} [CommRing R] (x y : R) : Expr → R
  | .int z => z
  | .u => x
  | .v => y
  | .add a b => value x y a+value x y b
  | .mul a b => value x y a*value x y b
  | .neg a => -value x y a

@[simp] theorem value_add {R : Type*} [CommRing R] (x y : R) (a b : Expr) :
    value x y (a+b)=value x y a+value x y b := rfl

@[simp] theorem value_mul {R : Type*} [CommRing R] (x y : R) (a b : Expr) :
    value x y (a*b)=value x y a*value x y b := rfl

@[simp] theorem value_sub {R : Type*} [CommRing R] (x y : R) (a b : Expr) :
    value x y (a-b)=value x y a-value x y b := (sub_eq_add_neg ..).symm

@[simp] theorem value_nat {R : Type*} [CommRing R] (x y : R) (n : ℕ) [n.AtLeastTwo] :
    value x y (OfNat.ofNat n)=(n:R) := by change ((n:ℤ):R)=_; simp

@[simp] theorem value_one {R : Type*} [CommRing R] (x y : R) : value x y 1=1 := by
  change ((1:ℤ):R)=1; simp

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : R) (e : Expr) : φ (value x y e)=value (φ x) (φ y) e := by
  induction e <;> simp_all [value]

def degreeBound (m n : ℕ) : Expr → ℕ
  | .int _ => 0
  | .u => m
  | .v => n
  | .add a b => max (degreeBound m n a) (degreeBound m n b)
  | .mul a b => degreeBound m n a + degreeBound m n b
  | .neg a => degreeBound m n a

theorem degree_le {R : Type*} [CommRing R] (x y : R[X]) {m n : ℕ}
    (hx : x.natDegree ≤ m) (hy : y.natDegree ≤ n) (e : Expr) :
    (value x y e).natDegree ≤ degreeBound m n e := by
  induction e with
  | int z => simp [value,degreeBound]
  | u => exact hx
  | v => exact hy
  | add a b ia ib =>
    exact natDegree_add_le_of_degree_le (ia.trans (le_max_left ..)) (ib.trans (le_max_right ..))
  | mul a b ia ib => exact (natDegree_mul_le ..).trans (Nat.add_le_add ia ib)
  | neg a ia => simpa [value,degreeBound] using ia

def dense {K : Type*} [Field K] (x y : List K) : Expr → List K
  | .int z => [z]
  | .u => x
  | .v => y
  | .add a b => plus (dense x y a) (dense x y b)
  | .mul a b => multiply (dense x y a) (dense x y b)
  | .neg a => times (-1) (dense x y a)

theorem asPoly_dense {K : Type*} [Field K] (x y : List K) (e : Expr) :
    asPoly (dense x y e)=value (asPoly x) (asPoly y) e := by
  induction e <;>
    simp_all [value,dense,asPoly,asPoly_plus,asPoly_multiply,asPoly_times]

end Expr

def cube (x : Expr) := x*x*x

def horner (x : Expr) : List ℤ → Expr
  | [] => 0
  | z::zs => zs.foldl (fun acc c => x*acc+.int c) (.int z)

def seed (rows : Point (List ℤ)) (x : Expr) : Point Expr := fun i =>
  horner (cube x) (rows i) * (if i=3 then x else 1)

def richmond (x : Expr) : Point Expr :=
  let k := 3*cube x
  let h := 1-k+k*k
  ![(1+k)*h,3*k-1-cube k,3*k*(1-k),3*x*h]

def polar (P Q : Point Expr) : Expr :=
  P 0*P 0*Q 0+P 1*P 1*Q 1+P 2*P 2*Q 2-P 3*P 3*Q 3

def secant (rows : Point (List ℤ)) : Point Expr :=
  let P := seed rows .u
  let Q := richmond .v
  fun i => polar Q P*P i-polar P Q*Q i

end ThreeCubesResearch.SectionExpressions

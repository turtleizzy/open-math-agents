import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Frobenius of the pair-sum cubic on the Fermat boundary at 19. -/
namespace ThreeCubesResearch.PairClassNineteen

abbrev K := ZMod 19
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

def boundary (r v : K) := r^3+(1-r)^3+v^3 = 0
instance (r v : K) : Decidable (boundary r v) := inferInstanceAs (Decidable (_=0))

def constant (r : K) := (2*r-1)/(3:K)
def normal (r v t : K) := t^3+v*t+constant r
def pair (x y z t : K) := t^3+(x+y)*z*t+(x+y)^2*(x-y)/(3:K)

def sign (r : K) : K :=
  if r=2 ∨ r=4 ∨ r=11 then -1 else if r=9 ∨ r=16 ∨ r=18 then 1 else 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem normalized_roots : ∀ r v : K, boundary r v →
    (Finset.univ.filter (fun t : K => normal r v t=0)).card =
      if r*(1-r)*v=0 then 3 else 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem normalized_exists : ∀ r v : K, boundary r v →
    ((∃ t : K, normal r v t=0) ↔ r*(1-r)*v=0) := by decide +kernel

/-- The three components represent the coefficients of 1,t,t², with
relation t³=−v*t−b. -/
structure Cubic where
  a : K
  b : K
  c : K
  deriving DecidableEq

def minus (u w : Cubic) : Cubic := ⟨u.a-w.a,u.b-w.b,u.c-w.c⟩
def ident : Cubic := ⟨0,1,0⟩
def multiply (v b : K) (u w : Cubic) : Cubic :=
  let u3 := u.b*w.c+u.c*w.b
  let u4 := u.c*w.c
  ⟨u.a*w.a-b*u3, u.a*w.b+u.b*w.a-v*u3-b*u4,
    u.a*w.c+u.b*w.b+u.c*w.a-v*u4⟩

def frob (v b : K) (t : Cubic) : Cubic :=
  let m := multiply v b
  let t2 := m t t
  let t4 := m t2 t2
  let t8 := m t4 t4
  let t16 := m t8 t8
  m (m t16 t2) t

def vandermonde (r v : K) : Cubic :=
  let b := constant r
  let s := frob v b ident
  let u := frob v b s
  multiply v b (minus ident s) (multiply v b (minus s u) (minus u ident))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem frobenius_sign : ∀ r v : K, boundary r v →
    vandermonde r v=⟨sign r,0,0⟩ := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem sign_zero : ∀ r v : K, boundary r v → (sign r=0 ↔ r*(1-r)*v=0) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem sign_rotate : ∀ r v : K, boundary r v → (1-r)+v ≠ 0 →
    sign ((1-r)/((1-r)+v))=sign r := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem sign_eisenstein : ∀ r v : K, boundary r v →
    let a := 7*r+11*(1-r)
    let b := 11*r+7*(1-r)
    a≠0 → b≠0 → (a/b)^6=(if sign r=1 then 7 else if sign r = -1 then 11 else 1) := by decide +kernel

/-- Normalizing the input and multiplying the output by the same pair sum
preserves the cubic up to the cube of that sum. -/
theorem normalize {x y : K} (hd : x+y≠0) (z t : K) :
    pair x y z ((x+y)*t)=(x+y)^3*normal (x/(x+y)) (z/(x+y)) t := by
  unfold pair normal constant
  field_simp [hd]
  ring

theorem at_nineteen {x y z : K} (hf : x^3+y^3+z^3=0) (hd : x+y≠0) :
    (∃ t : K, pair x y z t=0) ↔ x*y*z=0 := by
  have hy : 1-x/(x+y)=y/(x+y) := by field_simp [hd]; ring
  have hb : boundary (x/(x+y)) (z/(x+y)) := by
    unfold boundary
    rw [hy,div_pow,div_pow,div_pow,← add_div,← add_div,hf,zero_div]
  have he : (x/(x+y))*(1-x/(x+y))*(z/(x+y))=0 ↔ x*y*z=0 := by
    rw [hy,div_mul_div_comm,div_mul_div_comm,div_eq_zero_iff]
    simp [hd]
  rw [← he,← normalized_exists _ _ hb]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t/(x+y),?_⟩
    have h := normalize hd z (t/(x+y))
    rw [mul_div_cancel₀ _ hd,ht] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hd)
  · rintro ⟨t,ht⟩
    exact ⟨(x+y)*t,by rw [normalize hd,ht,mul_zero]⟩

#print axioms normalized_roots
#print axioms frobenius_sign
#print axioms sign_zero
#print axioms sign_rotate
#print axioms sign_eisenstein
#print axioms normalize
#print axioms at_nineteen
end ThreeCubesResearch.PairClassNineteen

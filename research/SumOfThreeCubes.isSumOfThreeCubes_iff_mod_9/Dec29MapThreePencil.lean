import Dec29MapThreeTop

/-! The degree test for families of triples on quadratic rings over a polynomial ring. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K]

def PairCubes {R : Type*} [CommRing R] (Q b x y r s p q : R) : Prop :=
  (x^3+3*x*y^2*Q)+(r^3+3*r*s^2*Q)+(p^3+3*p*q^2*Q)=b ∧
  (3*x^2*y+y^3*Q)+(3*r^2*s+s^3*Q)+(3*p^2*q+q^3*Q)=0

theorem PairCubes.factor {R : Type*} [CommRing R] {Q b x y r s p q : R}
    (h : PairCubes Q b x y r s p q) : ∃ W Z : R,
    p^3+3*p*q^2*Q-b = (x+r)*W+Q*(y+s)*Z ∧
    3*p^2*q+q^3*Q = (x+r)*Z+(y+s)*W := by
  refine ⟨-(x^2-x*r+r^2+Q*(y^2-y*s+s^2)),-(2*x*y-x*s-y*r+2*r*s),?_,?_⟩
  · linear_combination h.1
  · linear_combination h.2

/-- The reduced sum of the first pair has coefficients on the top two powers
of the conic variable given by fixed polynomials in the pencil parameter. -/
def Pencil (b : K) (d : ℕ) : Prop :=
  ∃ L M D : K[X], (L ≠ 0 ∨ M ≠ 0) ∧ D.natDegree = 3 ∧
    ∀ t : K, ∃ Q x y r s p q : K[X],
      PairCubes Q (C b) x y r s p q ∧ Top Q 2 (eval t D) ∧
      Top (x+r) (d+1) (eval t L) ∧ Top (y+s) d (eval t M)

theorem Pencil.degree [Infinite K] {b : K} {d : ℕ}
    (h : Pencil b d) (hb : ∀ t : K, t^3≠b) : 3 ∣ d+1 := by
  obtain ⟨L,M,D,hn,hd,rows⟩ := h
  obtain ⟨t,ht⟩ := odd_lead hn hd
  obtain ⟨Q,x,y,r,s,p,q,he,hQ,hA,hB⟩ := rows t
  obtain ⟨W,Z,h0,h1⟩ := he.factor
  exact conic_degree hb h0 h1 (norm_top hA hB hQ ht)

theorem Pencil.linked [CharZero K] {a b : K} {d : ℕ}
    [ir : Fact (Irreducible (X^3-C a))]
    (h : Pencil (AdjoinRoot.of (X^3-C a) b) d)
    (h3 : ¬3 ∣ d+1) : Linked a b := by
  have ha := (X_pow_sub_C_irreducible_iff_of_prime (by decide : Nat.Prime 3)).mp ir.out
  let _ : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R:=K))
  let _ : Infinite (RootRing a) := Infinite.of_injective _ (algebraMap K (RootRing a)).injective
  by_contra hn
  exact h3 (h.degree (fun _ he => hn (MapThree.linked ha he)))

theorem source_equation {R : Type*} [CommRing R] (x y t a : R) :
    4*(x^3+y^3+(a+t*(x+y))^3-a^3) =
      (x+y)*(3*(x-y)^2+(1+4*t^3)*(x+y)^2+12*a*t^2*(x+y)+12*t*a^2) := by
  ring

#print axioms source_equation
#print axioms PairCubes.factor
#print axioms Pencil.degree
#print axioms Pencil.linked

end ThreeCubesResearch.MapThree

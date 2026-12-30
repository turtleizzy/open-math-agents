import Dec30VTPower

/-! In characteristic three the first two orders of vanishing of a logarithmic derivative
at a separable test polynomial force the third. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset
open scoped Classical

set_option maxHeartbeats 2300000

noncomputable section

variable {B F : Poly} {S : Finset ℕ} {P : ℕ → Poly}

theorem third (F : Poly) : derivative (derivative (derivative F))=0 := by
  ext i
  simp only [coeff_derivative,coeff_zero,Nat.cast_add,Nat.cast_one]
  have h : ∀ a : ZMod 3, (a+1+1+1)*(a+1+1)*(a+1)=0 := by decide
  linear_combination F.coeff (i+1+1+1)*h i

theorem twice (B : Poly) : IsCoprime B (2:Poly) := by
  refine ⟨0,2,?_⟩
  have h := congrArg (C : ZMod 3 →+* Poly) (show (2:ZMod 3)*2=1 by decide)
  have w : C (2:ZMod 3)=(2:Poly) := by rw [show (2:ZMod 3)=1+1 by decide,map_add,map_one];ring
  simpa [w] using h

theorem deeper (q : IsCoprime B (derivative B)) (h : B^2 ∣ derivative F) :
    B^3∣derivative F := by
  obtain ⟨R,y⟩ := h
  have k := third F
  rw [y,show B^2=B*B by ring] at k
  simp only [derivative_mul,map_add] at k
  have w : B∣2*derivative B^2*R := by
    refine ⟨-(2*derivative (derivative B)*R+4*derivative B*derivative R+
      B*derivative (derivative R)),?_⟩
    linear_combination k
  obtain ⟨x,t⟩ := ((twice B).mul_right (q.pow_right (n:=2))).dvd_of_dvd_mul_left w
  exact ⟨x,by rw [y,t];ring⟩

theorem deepen (m : ℤ) (q : IsCoprime B (derivative B)) (v : ∀ p∈S, IsCoprime B (P p))
    (h : B^2∣num P S m) : B^3∣num P S m := by
  have y : IsCoprime B (den P S) := IsCoprime.prod_right v
  have r : IsCoprime B (powers P S m) :=
    IsCoprime.prod_right fun p t => (v p t).pow_right
  have z : B^2∣derivative (powers P S m) := by
    apply (y.pow_left (m:=2)).dvd_of_dvd_mul_right
    rw [identity]
    exact dvd_mul_of_dvd_right h _
  apply (r.pow_left (m:=3)).dvd_of_dvd_mul_left
  rw [←identity]
  exact dvd_mul_of_dvd_left (deeper q z) _

def residue (P : ℕ → Poly) (S : Finset ℕ) (B : Poly) (i : ℕ) (m : ℤ) :=
  (num P S m % B^2).coeff i

theorem residue_mark (P : ℕ → Poly) (S : Finset ℕ) (B : Poly) (i : ℕ) :
    AP.Mark (residue P S B i) := by
  intro a b x y
  have h : num P S (a*b)=num P S a+num P S b := by
    ext j
    rw [coeff_add]
    exact mark P S j a b x y
  unfold residue
  rw [h,Polynomial.add_mod,coeff_add]

theorem read {m : ℤ} (l : 0<B.natDegree)
    (h : ∀ i : ℕ, i<2*B.natDegree → residue P S B i m=0) :
    B^2∣num P S m := by
  apply EuclideanDomain.mod_eq_zero.mp
  by_contra y
  have v : (B^2).natDegree≠0 := by rw [natDegree_pow];positivity
  have k := Polynomial.natDegree_mod_lt (num P S m) v
  rw [natDegree_pow] at k
  have z := h _ k
  unfold residue at z
  rw [coeff_natDegree,leadingCoeff_eq_zero] at z
  exact y z

#print axioms deepen
#print axioms read

end

end ThreeCubesResearch.VT.Log

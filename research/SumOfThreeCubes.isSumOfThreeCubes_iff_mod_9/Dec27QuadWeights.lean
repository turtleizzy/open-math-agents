import Dec27StepBound

/-! A quadratic character estimate with a simple root in an extension field.
The Frobenius fixed points being counted need not include that root. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Polynomial
noncomputable section

variable {K : Type*} [Field K] {p m a b : ℕ}

abbrev Index (a b : ℕ) := Fin 2 × Fin b × Fin a

def order (p m : ℕ) (i : Index a b) := i.2.2.val+p*i.2.1.val+m*i.1.val

theorem inject (hm : p=2*m+1) (ha : 2*a+1<p) :
    Function.Injective (order (a:=a) (b:=b) p m) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ ⟨⟨l,hl⟩,⟨u,hu⟩,⟨v,hv⟩⟩ hh
  change k+p*j+m*i=v+p*u+m*l at hh
  have eq : 2*k+l+p*(2*j+i)=2*v+i+p*(2*u+l) := by
    rw [hm] at hh ⊢
    nlinarith only [hh]
  have eq' := congrArg (fun n => n%p) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show 2*k+l<p by omega),
    Nat.mod_eq_of_lt (show 2*v+i<p by omega)] at eq'
  have hi' : i=l := by omega
  subst l
  have hk' : k=v := by omega
  subst v
  have hj' : j=u := Nat.eq_of_mul_eq_mul_left (by omega : 0<p) (by omega)
  subst u
  rfl

def auxTerm (p m : ℕ) (x : K) (f : K[X]) (i : Index a b) :=
  (X-C x)^i.2.2.val * ((X-C x)^p)^i.2.1.val * f^(m*i.1.val)

theorem aux_ne (x : K) (f : K[X]) (hm : p=2*m+1) (ha : 2*a+1<p)
    (hf : f≠0) (hx : rootMultiplicity x f=1)
    (c : Index a b → K) (hc : c≠0) :
    (∑ i, C (c i)*auxTerm p m x f i) ≠ 0 := by
  refine mult_sum x _ _ ?_ ?_ hc
  · intro i
    unfold auxTerm
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x))
      (pow_ne_zero _ (pow_ne_zero _ (X_sub_C_ne_zero x)))) (pow_ne_zero _ hf)
  · have h : (fun i : Index a b => rootMultiplicity x (auxTerm p m x f i)) =
        order p m := by
      funext i
      have h1 := pow_ne_zero i.2.2.val (X_sub_C_ne_zero x)
      have h2 := pow_ne_zero i.2.1.val (pow_ne_zero p (X_sub_C_ne_zero x))
      unfold auxTerm order
      rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1 h2) (pow_ne_zero _ hf)),
        rootMultiplicity_mul (mul_ne_zero h1 h2),mult_power hf,
        mult_power (pow_ne_zero _ (X_sub_C_ne_zero x)),mult_power (X_sub_C_ne_zero x),
        mult_power (X_sub_C_ne_zero x),rootMultiplicity_X_sub_C_self,hx]
      ring
    rw [h]
    exact inject hm ha

#print axioms aux_ne
end
end ThreeCubesResearch.CubicStep.Quad

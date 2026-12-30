import Dec30NXQRoot

/-! The product character of a rotated Eisenstein integer with real reductions. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

variable {q : ℕ} {C : Eis} {l : List ℕ}

theorem prime_exp (p : q.Prime) (h : q≠3) : (q:ℤ)^2=1+3*(exponent q:ℤ) := by
  by_cases a : q%3=1
  · obtain ⟨v,m⟩ : ∃ v, q=3*v+1 := ⟨q/3,by omega⟩
    have k : exponent q=3*v*v+2*v := by
      unfold exponent
      rw [m,show (3*v+1)^2=3*(3*v*v+2*v)+1 by ring,Nat.add_sub_cancel,
        Nat.mul_div_cancel_left _ (by decide : 0<3)]
    rw [k,m]
    push_cast
    ring
  have i := (exponents (CubicLocal.inert p h a).2).1
  exact_mod_cast (show q^2=1+3*exponent q by omega)

theorem product (f : ℕ → Eis) (h : ∀ q∈l, q.Prime ∧ q≠3 ∧ f q=root^exponent q) :
    ∃ r : ℕ, ∃ k : ℤ, (l.map f).prod=root^r ∧ (l.prod:ℤ)^2=1+3*r+9*k := by
  induction l with
  | nil => exact ⟨0,0,by simp,by simp⟩
  | cons q l ih =>
    obtain ⟨r,k,i,j⟩ := ih (fun p hp => h p (by simp [hp]))
    obtain ⟨p,t,g⟩ := h q (by simp)
    exact ⟨exponent q+r,k+(exponent q:ℤ)*(r+3*k),
      by simp only [List.map_cons,List.prod_cons,g,i,pow_add],by
        rw [List.prod_cons,Nat.cast_mul,mul_pow,j,prime_exp p t,Nat.cast_add]
        ring⟩

theorem rotated (h : Balanced l (root*C)) (r : Regular l C)
    (m : ∀ q∈l, q≠3 ∧ (q:ℤ)∣C.im) : 9∣(l.prod:ℤ)^2-1 := by
  obtain ⟨f,hf,v⟩ := h
  have a : ∀ q∈l, q.Prime ∧ q≠3 ∧ f q=root^exponent q := by
    intro q hq
    obtain ⟨p,n⟩ := r q hq
    obtain ⟨e,i⟩ := m q hq
    exact ⟨p,e,rotated_value p e n i (hf q hq)⟩
  obtain ⟨j,k,i,b⟩ := product f a
  obtain ⟨z,w⟩ := primitive_root.dvd_of_pow_eq_one j (i.symm.trans v)
  exact ⟨(z:ℤ)+k,by omega⟩

#print axioms rotated
end Tangent

end ThreeCubesResearch.NX

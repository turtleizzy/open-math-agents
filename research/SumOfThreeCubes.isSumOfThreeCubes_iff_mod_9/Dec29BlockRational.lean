import Dec29StrideRecover

/-! The dyadic limit alone supplies a common rational center. -/
namespace ThreeCubesResearch.Block

open Stride XS

variable {U : Vec} {v : ℕ → Vec} {n : ℤ} {L : ℕ} {X Y Z : ℤ_[2]}

theorem rational (hn : ¬ Represented n)
    (h : Carrier U v n L (X:ℚ_[2]) Y Z) : RatValue (X:ℚ_[2]) := by
  obtain ⟨a,ha⟩ := unique_square hn U v L
  obtain ⟨b,hb⟩ := unique_square hn (rot U) (fun i => rot (v i)) L
  obtain ⟨c,hc⟩ := unique_square hn (rot (rot U)) (fun i => rot (rot (v i))) L
  have nz : n≠0 := fun e => hn ⟨0,0,0,by simp [e]⟩
  have x : RatValue ((X:ℚ_[2])^2) := ⟨a,ha h⟩
  have y : RatValue ((Y:ℚ_[2])^2) := ⟨b,hb h.rotate⟩
  have z : RatValue ((Z:ℚ_[2])^2) := ⟨c,hc h.rotate.rotate⟩
  refine root_radical nz x y z ?_ ?_ h.value
  · intro e
    exact hn (single (x:=(Z:ℚ_[2])) ⟨Z,rfl⟩ z (by linear_combination h.value-e))
  · intro e
    exact hn (single (x:=(Y:ℚ_[2])) ⟨Y,rfl⟩ y (by linear_combination h.value-e))

theorem clear (r : RatValue (X:ℚ_[2])) :
    ∃ d a : ℤ, d≠0 ∧ (a:ℚ_[2]) = d*(X:ℚ_[2]) := by
  obtain ⟨x,q⟩ := r
  refine ⟨x.den,x.num,by exact_mod_cast x.den_ne_zero,?_⟩
  rw [←q,mul_comm]
  exact_mod_cast x.mul_den_eq_num.symm

theorem common (hn : ¬ Represented n)
    (h : Carrier U v n L (X:ℚ_[2]) Y Z) :
    ∃ (D : ℤ) (A : Vec), D≠0 ∧ (A 0:ℚ_[2])=D*(X:ℚ_[2]) ∧
      (A 1:ℚ_[2])=D*(Y:ℚ_[2]) ∧ (A 2:ℚ_[2])=D*(Z:ℚ_[2]) := by
  obtain ⟨d,a,nd,e⟩ := clear (rational hn h)
  obtain ⟨f,b,nf,g⟩ := clear (rational hn h.rotate)
  obtain ⟨k,c,nk,r⟩ := clear (rational hn h.rotate.rotate)
  refine ⟨d*f*k,![a*f*k,b*d*k,c*d*f],mul_ne_zero (mul_ne_zero nd nf) nk,?_,?_,?_⟩
  · change ((a*f*k:ℤ):ℚ_[2])=_
    push_cast
    rw [e];ring
  · change ((b*d*k:ℤ):ℚ_[2])=_
    push_cast
    rw [g];ring
  · change ((c*d*f:ℤ):ℚ_[2])=_
    push_cast
    rw [r];ring

#print axioms common

end ThreeCubesResearch.Block

import Mathlib

/-! Small integral interpolation coefficients with prescribed divisibility. -/
namespace ThreeCubesResearch.Splice

variable {D E G B : ℤ}

theorem bezout (h : IsCoprime D E) (e : E≠0) :
    ∃ a b : ℤ, a*D+b*E=1 ∧ |a|≤|E| ∧ |b|≤|D| +1 := by
  obtain ⟨s,t,u⟩ := h
  let a := s%E
  let b := t+D*(s/E)
  have v : a*D+b*E=1 := by
    unfold a b
    linear_combination u+D*(Int.emod_add_mul_ediv s E)
  have w : |a|≤|E| := by
    rw [abs_of_nonneg (Int.emod_nonneg s e),Int.abs_eq_natAbs E]
    exact (Int.emod_lt _ e).le
  refine ⟨a,b,v,w,?_⟩
  have p := abs_pos.mpr e
  apply le_of_mul_le_mul_right _ p
  calc
    |b| *|E| = |1-a*D| := by rw [←abs_mul,show b*E=1-a*D by linarith]
    _ ≤ |(1:ℤ)| + |a*D| := abs_sub _ _
    _ ≤ |E| + |E| *|D| := by
      rw [abs_one,abs_mul]
      exact add_le_add (by omega) (mul_le_mul_of_nonneg_right w (abs_nonneg _))
    _ = (|D| +1)*|E| := by ring

structure Weights (D E G B a b : ℤ) : Prop where
  eq : a*D+b*E=1
  left : B^2 ∣ a
  right : G ∣ b
  a_le : |a| ≤ |E| * (G*B^2)
  b_le : |b| ≤ (|D| +1) * (G*B^2)

theorem weights (g : 0< G) (l : 0< B) (e : E≠0)
    (h : IsCoprime D E) (i : IsCoprime D G)
    (j : IsCoprime B E) (k : IsCoprime B G) :
    ∃ a b, Weights D E G B a b := by
  have p : IsCoprime (D*B^2) (E*G) :=
    (h.mul_right i).mul_left (j.mul_right k).pow_left
  obtain ⟨a,b,q,u,v⟩ := bezout p (mul_ne_zero e g.ne')
  refine ⟨a*B^2,b*G,⟨by linear_combination q,
    dvd_mul_left _ _,dvd_mul_left _ _,?_,?_⟩⟩
  · rw [abs_mul,abs_of_pos (by positivity : 0< B^2)]
    rw [abs_mul,abs_of_pos g] at u
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right u (by positivity)
  · rw [abs_mul,abs_of_pos g]
    rw [abs_mul,abs_of_pos (by positivity : 0< B^2)] at v
    have t : (1:ℤ) ≤ B^2 := one_le_pow₀ (by omega)
    exact (mul_le_mul_of_nonneg_right (v.trans (add_le_add le_rfl t)) g.le).trans_eq (by ring)

#print axioms bezout
#print axioms weights

end ThreeCubesResearch.Splice

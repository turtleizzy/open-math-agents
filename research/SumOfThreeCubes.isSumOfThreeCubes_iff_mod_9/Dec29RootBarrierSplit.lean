import Dec29RootBarrierDirichlet

/-! A small homogeneous multiplier or a larger multiplier in one prescribed congruence class. -/
namespace ThreeCubesResearch.RootBarrier

variable {B D K H d a z : ℤ}

theorem large_step (p : 0< B) (h : 0< K) (b : 0< d) (li : d≤ K)
    (c : IsCoprime a d) (e : K*|d*(D*z)-a*B|≤ B) :
    ∃ r k : ℤ, K≤ r ∧ r≤2*K ∧ B∣k-(1+D*r)*z ∧ d*|k|≤3*B := by
  let t := d*z/B
  obtain ⟨r,l,m,o,f⟩ := shift b c K t
  have u : r≤2*K := by omega
  refine ⟨r,(1+D*r)*z-B*o,l,u,⟨-o,by ring⟩,?_⟩
  rw [←abs_of_pos b,←abs_mul]
  have eq : d*((1+D*r)*z-B*o)=(d*z)%B+r*(d*(D*z)-a*B) := by
    unfold t at f
    linear_combination B*f-Int.emod_add_mul_ediv (d*z) B
  rw [eq]
  apply (abs_add_le _ _).trans
  have k := Int.emod_lt (d*z) p.ne'
  rw [Int.natAbs_of_nonneg p.le] at k
  rw [abs_of_nonneg (Int.emod_nonneg _ p.ne'),abs_mul,abs_of_pos (h.trans_le l)]
  linarith [mul_le_mul_of_nonneg_right u (abs_nonneg (d*(D*z)-a*B))]

theorem split_step (p : 0< B) (h : 0< K) (w : 0< D) (H z : ℤ) :
    (∃ G k : ℤ, 0< G ∧ G≤ D*H ∧ B∣k-G*z ∧ K*|k|≤ B) ∨
    (∃ r k : ℤ, K≤ r ∧ r≤2*K ∧ B∣k-(1+D*r)*z ∧ H*|k|≤3*B) := by
  obtain ⟨a,d,b,li,c,e⟩ := reduced p h (D*z)
  rcases le_total d H with s|s
  · refine Or.inl ⟨D*d,d*(D*z)-a*B,by positivity,mul_le_mul_of_nonneg_left s w.le,
      ⟨-a,by ring⟩,e⟩
  · obtain ⟨r,k,l,u,f,z⟩ := large_step p h b li c e
    exact Or.inr ⟨r,k,l,u,f,(mul_le_mul_of_nonneg_right s (abs_nonneg k)).trans z⟩

#print axioms large_step
#print axioms split_step

end ThreeCubesResearch.RootBarrier

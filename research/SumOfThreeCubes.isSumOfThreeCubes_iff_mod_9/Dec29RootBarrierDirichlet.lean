import Dec29SevenLine

/-! A reduced rational approximation and a short progression of integer multipliers. -/
namespace ThreeCubesResearch.RootBarrier

variable {D B K d a z : ℤ}

theorem reduced (p : 0< B) (h : 0< K) (z : ℤ) :
    ∃ a d : ℤ, 0< d ∧ d≤ K ∧ IsCoprime a d ∧ K*|d*z-a*B| ≤ B := by
  obtain ⟨u,g,s⟩ := Real.exists_rat_abs_sub_le_and_den_le ((z:ℝ)/B)
    (n:=K.toNat) (by omega)
  have hp := u.den_pos
  have j : (0:ℝ)< u.den := by positivity
  have l : (0:ℝ)< B := by positivity
  have k : (0:ℝ)< K := by positivity
  refine ⟨u.num,u.den,by positivity,by omega,Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using u.reduced),?_⟩
  rw [Rat.cast_def,div_sub_div _ _ l.ne' j.ne',abs_div,abs_of_pos (by positivity : (0:ℝ)< B*u.den),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (K.toNat:ℝ)=(K:ℝ) by exact_mod_cast Int.toNat_of_nonneg h.le] at g
  rw [mul_comm (B:ℝ) (u.num:ℝ)] at g
  have e : (K:ℝ)*|(u.den:ℝ)*z-u.num*B|≤ B := by
    rw [mul_comm (u.den:ℝ)]
    apply le_of_mul_le_mul_right _ j
    linarith [mul_nonneg (abs_nonneg ((z:ℝ)*u.den-u.num*B)) j.le]
  exact_mod_cast e

theorem shift (p : 0< d) (co : IsCoprime a d) (K t : ℤ) :
    ∃ r : ℤ, K≤ r ∧ r< K+d ∧ d∣t+r*a := by
  obtain ⟨u,v,e⟩ := co
  let y := -u*(t+K*a)
  have hi := Int.emod_lt y p.ne'
  rw [Int.natAbs_of_nonneg p.le] at hi
  refine ⟨K+y%d,le_add_of_nonneg_right (Int.emod_nonneg y p.ne'),by omega,
    v*(t+K*a)-(y/d)*a,?_⟩
  have l := Int.emod_add_mul_ediv y d
  unfold y at *
  linear_combination a*l-(t+K*a)*e

#print axioms reduced
#print axioms shift

end ThreeCubesResearch.RootBarrier

import Dec30LadderAvoid

/-! Every short marked vector admits a scalar approximation with a power saving on both entries. -/
namespace ThreeCubesResearch.Ladder

open Stride Switch RootBarrier Block

variable {A W : Vec} {X E b : ℕ} {K C i j z : ℤ}

theorem stamp (p : 0< b) (f : Unavailable b A W E X K)
    (t : Enough E K C) (e : 0< E) (x : 0< X)
    (nz : i≠0 ∨ j≠0) (h : Mark A W (X^(depth b)) i j z)
    (l : |i|≤ C*(X:ℤ)^(side b)) (u : |j|≤ C*(X:ℤ)^(side b)) :
    ∃ G k : ℤ, 0< G ∧ G≤ E*(X:ℤ)^(cap b) ∧ |k|≤(X:ℤ)^(cap b+2*m b) ∧
      (X:ℤ)^(depth b)∣k-G*z := by
  have xp : 0<(X:ℤ) := by positivity
  have ep : 0<(E:ℤ) := by positivity
  obtain ⟨_,ce,se,lt,_⟩ := scale_eqs p
  rcases split_step (by positivity : 0<(X:ℤ)^(depth b))
    (by positivity : 0<(X:ℤ)^(step b)) ep ((X:ℤ)^(cap b)) z with s|a
  · obtain ⟨G,k,g,bg,d,short⟩ := s
    refine ⟨G,k,g,bg,?_,d⟩
    apply le_of_mul_le_mul_left _ (pow_pos xp (step b))
    rwa [←pow_add,se]
  obtain ⟨r,k,lo,hi,d,s⟩ := a
  obtain ⟨low,high⟩ := step_height xp ep lo hi
  have gp := (pow_pos xp _).trans_le low
  have rp := (pow_pos xp _).trans_le lo
  have cast : (↑(1+E*r.toNat : ℕ):ℤ)=1+E*r := by push_cast;rw [Int.toNat_of_nonneg rp.le]
  have gl : X^(step b)≤1+E*r.toNat := by rw [←cast] at low;exact_mod_cast low
  exfalso
  refine f nz h lt (costs p).1 (step_coprime _ _) gl
    (dvd_of_eq cast) gp d (times_scale xp high l gp.le t.high)
    (times_scale xp high u gp.le t.high) ?_
  apply (cancel_scale (a:=cap b) (b:=price b) xp _).trans
    (mul_le_mul_of_nonneg_right t.lo (by positivity))
  rw [ce]
  exact s.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (by omega)) (by decide))

#print axioms stamp

end ThreeCubesResearch.Ladder

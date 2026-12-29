import Dec29ICNBand

/-! An effective common divisor bound with matrix data fixed at the start. -/
namespace ThreeCubesResearch.ICN
open Real
variable {I : Type*} [Fintype I] [DecidableEq I]
  {m : ℕ} {w : I → ZMod m} {k B a b u d : ℤ} {A L C : ℝ}

theorem reach_band (e : Bases I k B) (x : Box k B w 2 2 2 a b u 1 d)
    (he : wall 1 d a b u) (hB : size B ≤ C) (hC : 2 ≤ C)
    (hb : b ≠ 0) (hs : |size a - rho*size b| ≤ C-2)
    (j : ℕ) (hL : 4*C*(rho^j)^2 ≤ size b) :
    ∃ p q r a' b' u' h' d', Box k B w p q r a' b' u' h' d' ∧
      wall h' d' a' b' u' ∧ Band (rho^j) (size b / rho^j) C q a' b' := by
  induction j with
  | zero =>
    simp only [pow_zero,div_one]
    exact ⟨_,_,_,_,_,_,_,_,x,he,⟨le_rfl,by norm_num,hb,by simpa using hs,
      by simp; linarith⟩⟩
  | succ j ih =>
    have h1 : (1:ℝ) ≤ rho := by linarith [rho_bounds.1]
    have h2 : 4*C*(rho^j)^2 ≤ size b := by
      have hp := pow_le_pow_right₀ h1 (Nat.le_succ j)
      exact le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hp 2) (by linarith)) hL
    obtain ⟨p,q,r,a',b',u',h',d',x',he',t⟩ := ih h2
    have st : 4*C*rho^j ≤ size b/rho^j := by
      rw [le_div_iff₀ (pow_pos rho_pos _)]
      nlinarith only [h2]
    have t' := t.next x' e he' hB hC st
    rw [←div_mul_eq_div_div,←pow_succ,←pow_succ'] at t'
    exact ⟨_,_,_,_,_,_,_,_,x'.next e,(forward he').2,t'⟩

theorem pick_depth (hC : 2 ≤ C) (hL : 4*C ≤ L) :
    ∃ j : ℕ, 4*C*(rho^j)^2 ≤ L ∧ L < 36*C*(rho^j)^2 := by
  have hp : 0 < 4*C := by linarith
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near
    (show 1 ≤ L/(4*C) by rw [le_div_iff₀ hp];linarith)
    (show 1 < rho^2 by nlinarith [rho_bounds.1])
  rw [←pow_mul,Nat.mul_comm,pow_mul,le_div_iff₀ hp] at h₁
  rw [pow_succ,←pow_mul,Nat.mul_comm 2 j,pow_mul,div_lt_iff₀ hp] at h₂
  have h := mul_le_mul_of_nonneg_left
    (show rho^2 ≤ 9 by nlinarith [rho_pos,rho_bounds.2])
    (mul_nonneg (sq_nonneg (rho^j)) hp.le)
  exact ⟨j,by linarith,by linarith⟩

theorem log_from_bound {r : ℤ} {D : ℕ} (hm : m ≠ 0) (hr : r ≠ 0)
    (e : (m:ℤ) ≤ D.factorial * (2*|r|^2)^D) :
    log m ≤ log D.factorial + D*(1+2*size r) := by
  have hp : (0:ℝ) < (|r|:ℤ) := by exact_mod_cast abs_pos.mpr hr
  have eq : (m:ℝ) ≤ D.factorial * (2*((|r|:ℤ):ℝ)^2)^D := by exact_mod_cast e
  have h := log_le_log (by positivity) eq
  have hd : (0:ℝ) < D.factorial := by exact_mod_cast Nat.factorial_pos D
  rw [log_mul hd.ne' (by positivity),log_pow,log_mul (by norm_num) (by positivity),
    log_pow] at h
  norm_num at h
  unfold size
  rw [Int.cast_abs,log_abs]
  linarith [mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α:=ℝ) D)]

theorem matrix_log_bound (e : Bases I k B) (x : Box k B w 2 2 2 a b u 1 d)
    (he : wall 1 d a b u) (hB : size B ≤ C) (hC : 2 ≤ C)
    (hb : b ≠ 0) (hs : |size a - rho*size b| ≤ C-2) (hL : 4*C ≤ size b)
    {i : I} (hw : w i = 1) (hm : m ≠ 0) :
    log m ≤ log (Fintype.card I).factorial +
      Fintype.card I * (1+74*C*√(size b)) := by
  obtain ⟨j,hj,hj'⟩ := pick_depth hC hL
  obtain ⟨p,q,r,a',b',u',h',d',x',_,t⟩ := reach_band e x he hB hC hb hs j hj
  have hp := pow_pos rho_pos j
  have hl : 4*C*rho^j ≤ size b / rho^j := by
    rw [le_div_iff₀ hp]
    nlinarith only [hj]
  have hd := x'.tb.final_bound e (x'.pp.trans x'.pq) hw (t.big e hB hC hl)
  have hu := log_from_bound hm t.nz hd
  have h₁ : size b / rho^j < 36*C*rho^j := by
    rw [div_lt_iff₀ hp]
    nlinarith only [hj']
  have h₂ : rho^j ≤ √(size b) := by
    rw [le_sqrt hp.le (size_nonneg hb)]
    exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)) hj
  have h₃ : size b' ≤ 37*C*√(size b) := by
    linarith [(abs_sub_le_iff.mp t.size_b).1,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C by linarith)]
  exact hu.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))

#print axioms reach_band
#print axioms matrix_log_bound
end ThreeCubesResearch.ICN

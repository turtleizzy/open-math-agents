import WestzynthiusCover
import WestzynthiusReserve
import PrimeRecurrence
import Mathlib.NumberTheory.Bertrand

namespace A399669.Westzynthius
open Finset Filter Real Topology

/-- The next prime after the starting point bounds the whole interval's length
by one gap. Bertrand's theorem also controls the location of that prime. -/
theorem gap_after_interval (x L : ℕ) (hx : 3≤x) (hn : ∀t∈Icc 1 L,¬(x+t).Prime) :
    ∃ q, x+L<q ∧ q≤2*x ∧ q.Prime ∧ L<priorGap q := by
  obtain ⟨r,hr,hxr,hr2⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have ex : ∃ n : ℕ, n.Prime ∧ x<n := ⟨r,hr,hxr⟩
  let q := Nat.find ex
  obtain ⟨hq,hxq⟩ := Nat.find_spec ex
  have hqr : q≤r := Nat.find_min' ex ⟨hr,hxr⟩
  have hqL : x+L<q := by
    by_contra! h
    have ht : q-x∈Icc 1 L := mem_Icc.2 ⟨by dsimp [q];omega,by omega⟩
    exact hn _ ht (by convert hq using 1;simp [q,show x≤Nat.find ex by omega])
  have hlast : lastOddPrime (q-1)≤x := by
    by_contra! h
    have he : q≤lastOddPrime (q-1) := Nat.find_min' ex ⟨lastOddPrime_prime _,h⟩
    have := lastOddPrime_bound (q-1)
    omega
  exact ⟨q,hqL,hqr.trans hr2,hq,by unfold priorGap;omega⟩

private lemma log_location (Y q : ℕ) (hY : 1≤Y) (hq : q.Prime)
    (hl : q≤4*primorial (2*Y)) : log (q:ℝ) ≤ 9*Y := by
  have he := hl.trans (Nat.mul_le_mul_left 4 (primorial_le_four_pow (2*Y)))
  have hf : 0 < (4:ℝ) := by norm_num
  have hr : (q:ℝ)≤4*(4:ℝ)^(2*Y) := by exact_mod_cast he
  have hlog := log_le_log (by exact_mod_cast hq.pos) hr
  rw [log_mul hf.ne' (pow_pos hf _).ne',log_pow] at hlog
  have h4 : log (4:ℝ) ≤ 3 := by linarith [log_le_sub_one_of_pos hf]
  push_cast at hlog
  have hx : (1:ℝ)≤Y := by exact_mod_cast hY
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α:=ℝ) Y)]

/-- Westzynthius's qualitative prime-gap theorem. For each prescribed
constant there are arbitrarily large primes with a larger normalized gap. -/
theorem superlog_prime_gaps (K N : ℕ) : ∃ q, N<q ∧ 3<q ∧ q.Prime ∧
    (K:ℝ)*log q < (priorGap q:ℝ) := by
  let A := 10*K+1
  have hA : 0<A := by dsimp [A];omega
  obtain ⟨P,Z,hP,hAZ,hs⟩ := exists_sparse_survivors A hA
  obtain ⟨Y,hY,hS,hR⟩ := ((eventually_ge_atTop (max (max Z N) 3)).and (hs.and reserve_abundant)).exists
  have hY3 : 3≤Y := by omega
  have hYpos : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
  have hlog := log_pos (by exact_mod_cast (show 1<Y by omega) : 1<(Y:ℝ))
  have hcard : (survivors A Z Y P).card ≤ ((2*Y).primesLE \ Y.primesLE).card := by
    by_contra! hbad
    have h : ((reserve Y).card:ℝ) ≤ (survivors A Z Y P).card := by exact_mod_cast hbad.le
    have hh := mul_le_mul_of_nonneg_right h (div_nonneg hlog.le hYpos.le)
    rw [←mul_div_assoc,←mul_div_assoc] at hh
    linarith
  obtain ⟨a,ha⟩ := assign_residues A Z Y P (by omega) hP hcard
  obtain ⟨x,hxl,hxu,hxprime⟩ := realize_cover (A*Y) Y a ha
  have hx3 : 3≤x := by
    have he : primorial 3≤primorial (2*Y) := primorial_mono (by omega)
    have h : 3≤primorial 3 := by decide
    omega
  obtain ⟨q,hqL,hqu,hq,hgap⟩ := gap_after_interval x (A*Y) hx3 hxprime
  have hAY : Y≤A*Y := Nat.le_mul_of_pos_left _ hA
  have hlogq := log_location Y q (by omega) hq (by omega)
  have h₁ := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg (α:=ℝ) K)
  have h₂ : (A:ℝ)*Y < priorGap q := by exact_mod_cast hgap
  dsimp [A] at h₂
  push_cast at h₂
  exact ⟨q,by omega,by omega,hq,by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) hYpos.le]⟩

end A399669.Westzynthius
#print axioms A399669.Westzynthius.gap_after_interval
#print axioms A399669.Westzynthius.superlog_prime_gaps

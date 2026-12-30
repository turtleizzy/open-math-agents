import Dec30IXAuxRows

/-! In the range of exactly one prime factor, the divided binomial matrix has full rank. -/
namespace ThreeCubesResearch.IX.AuxChoose

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem small_factorial (n : ℕ) (hn : n < 2*p) :
    padicValNat p n.factorial = if p ≤ n then 1 else 0 := by
  have hp0 := hp.out.pos
  induction n with
  | zero => simp [hp0.ne']
  | succ n ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
        ih (by omega)]
    by_cases he : p = n+1
    · rw [← he, padicValNat_self]
      split_ifs <;> omega
    have hnd : ¬p ∣ n+1 := by
      intro hd
      have hle := Nat.le_of_dvd (by omega) hd
      have hle' := Nat.le_of_dvd (show 0 < n+1-p by omega) (Nat.dvd_sub hd dvd_rfl)
      omega
    rw [padicValNat.eq_zero_of_not_dvd hnd]
    split_ifs <;> omega

theorem middle {n k : ℕ} (hpn : p ≤ n) (hn : n < 2*p)
    (hk : k < p) (hk' : n < p+k) :
    p ∣ n.choose k ∧ ¬p ∣ n.choose k / p := by
  have hk0 : k ≤ n := by omega
  have hz := Nat.choose_pos hk0
  have he := congrArg (padicValNat p) (Nat.choose_mul_factorial_mul_factorial hk0)

  rw [padicValNat.mul (mul_ne_zero hz.ne' (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul hz.ne' (Nat.factorial_ne_zero _),
      small_factorial _ (by omega), small_factorial _ (by omega), small_factorial _ hn] at he
  have h1 : padicValNat p (n.choose k) = 1 := by split_ifs at he <;> omega
  have hd := (dvd_iff_padicValNat_ne_zero hz.ne').mpr (by omega : padicValNat p (n.choose k) ≠ 0)
  have hne : n.choose k / p ≠ 0 := by
    intro he'
    have ha := Nat.mul_div_cancel' hd
    rw [he', mul_zero] at ha
    omega
  refine ⟨hd, ?_⟩
  rw [dvd_iff_padicValNat_ne_zero hne, padicValNat.div_of_dvd hd, h1, padicValNat_self]
  simp

variable {K : Type*} [Field K] [CharP K p]

omit hp in
private lemma cast_ne {i j : ℕ} (h : i < j) (h' : j < p) : (i:K) ≠ j := by
  intro he
  have ha : ((j-i : ℕ) : K) = 0 := by rw [Nat.cast_sub h.le, he, sub_self]
  have hd := (CharP.cast_eq_zero_iff K p _).mp ha
  have := Nat.le_of_dvd (by omega : 0 < j-i) hd
  omega

private lemma step {n x i : ℕ} (hpn : p ≤ n) (hn : n < 2*p)
    (hx : x < p) (hxi : n+1+i < p+x) :
    ((-1 : K)^(i+1) * ↑(n.choose (x-(i+1)) / p)) * ((x:K) - ↑(n-p+1+i)) =
      ((-1 : K)^i * ↑(n.choose (x-i) / p)) * ((x:K) - i) := by
  have hd₁ := (middle (k := x-i) hpn hn (by omega) (by omega)).1
  have hd₂ := (middle (k := x-(i+1)) hpn hn (by omega) (by omega)).1
  have h1 : n.choose (x-i) / p * (x-i) =
      n.choose (x-(i+1)) / p * (n - (x-(i+1))) := by
    apply Nat.mul_left_cancel hp.out.pos
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]
    simpa [show x-(i+1)+1=x-i by omega] using Nat.choose_succ_right_eq n (x-(i+1))
  have h2 := congrArg (Nat.cast (R := K)) h1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ x),
      Nat.cast_sub (by omega : x-(i+1) ≤ n), Nat.cast_sub (by omega : i+1 ≤ x)] at h2
  rw [Nat.cast_add, Nat.cast_one] at h2
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hpn, CharP.cast_eq_zero K p, Nat.cast_one,
      mul_assoc ((-1:K)^i), h2, pow_succ]
  ring

/-- Consecutive signed binomial coefficients divided by p. The row
indices lie entirely in the region with exactly one factor of p. -/
theorem divided_rows {n d : ℕ} (hpn : p ≤ n) (hn : n < 2*p)
    (x : Fin (d+1) → ℕ) (c : ℕ → K)
    (hx : Function.Injective x) (hx' : ∀ j, x j < p)
    (hxi : ∀ j, n+d < p+x j)
    (h : ∀ j, ∑ i ∈ range (d+1), c i * ((-1 : K)^i * ↑(n.choose (x j-i) / p)) = 0) :
    ∀ i ≤ d, c i = 0 := by
  have hb := hxi 0
  have hb' := hx' 0
  apply AuxRows.rows (fun i => (i:K)) (fun i => (↑(n-p+1+i):K)) (fun j => (x j:K))
    (fun j i => (-1:K)^i * ↑(n.choose (x j-i) / p)) c _ _ _ _ _ _ h
  · exact fun i hi j hj => cast_ne (p := p) hj (by omega)
  · intro i hi j hij hj
    exact (cast_ne (p := p) (show i < n-p+1+j by omega) (by omega)).symm
  · intro i j he
    apply hx
    rcases lt_trichotomy (x i) (x j) with hlt |heq|hgt
    · exact False.elim (cast_ne (p := p) hlt (hx' j) he)
    · exact heq
    · exact False.elim (cast_ne (p := p) hgt (hx' i) he.symm)
  · intro j i hi
    have := hxi j
    exact (cast_ne (p := p) (show n-p+1+i < x j by omega) (hx' j)).symm
  · intro j
    have := hxi j
    simp only [pow_zero, one_mul, Nat.sub_zero]
    exact (CharP.cast_eq_zero_iff K p _).not.mpr (middle hpn hn (hx' j) (by omega)).2
  · intro j i hi
    have := hxi j
    exact step hpn hn (hx' j) (by omega)

#print axioms small_factorial
#print axioms middle
#print axioms divided_rows


theorem unsigned_rows {n d : ℕ} (hpn : p ≤ n) (hn : n < 2*p)
    (x : Fin (d+1) → ℕ) (c : ℕ → K)
    (hx : Function.Injective x) (hx' : ∀ j, x j < p)
    (hxi : ∀ j, n+d < p+x j)
    (h : ∀ j, ∑ i ∈ range (d+1), c i * ↑(n.choose (x j-i) / p) = 0) :
    ∀ i ≤ d, c i = 0 := by
  have hh (j : Fin (d+1)) : ∑ i ∈ range (d+1),
      ((-1:K)^i * c i) * ((-1 : K)^i * ↑(n.choose (x j-i) / p)) = 0 := by
    rw [← h j]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  intro i hi
  exact (mul_eq_zero.mp (divided_rows hpn hn x _ hx hx' hxi hh i hi)).resolve_left (by simp)

#print axioms unsigned_rows

end ThreeCubesResearch.IX.AuxChoose

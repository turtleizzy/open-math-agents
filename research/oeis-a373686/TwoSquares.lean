import SquareResidues
import SmallSquares
import Practical

namespace A373686
open Finset

lemma square_scale {n : ℕ} (hn : 450 < n) : ∃ j m : ℕ,
    (m=30*5^j ∨ m=42*5^j ∨ m=78*5^j) ∧ m^2 < 2*n ∧ n ≤ 2*m^2 := by
  let P := fun j : ℕ => 2*n ≤ (30*5^j)^2
  have hP : ∃ j, P j := by
    refine ⟨2*n,?_⟩
    have h := Nat.lt_two_pow_self (n:=2*n)
    have ht : 2^(2*n) ≤ 5^(2*n) := Nat.pow_le_pow_left (by decide) _
    dsimp [P]
    nlinarith
  have hpos : 0 < Nat.find hP := by
    by_contra! h
    have hz : Nat.find hP = 0 := by omega
    have hh := Nat.find_spec hP
    rw [hz] at hh
    dsimp [P] at hh
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hnext := Nat.find_spec hP
  have hprev := Nat.find_min hP (show j < Nat.find hP by omega)
  rw [hj] at hnext
  simp only [P,pow_succ] at hnext
  dsimp [P] at hprev
  by_cases h1 : n ≤ 2*(30*5^j)^2
  · exact ⟨j,_,Or.inl rfl,by omega,h1⟩
  by_cases h2 : n ≤ 2*(42*5^j)^2
  · exact ⟨j,_,Or.inr (Or.inl rfl),by nlinarith,h2⟩
  · exact ⟨j,_,Or.inr (Or.inr rfl),by nlinarith,by nlinarith⟩

lemma sigma_multiple_six {m : ℕ} (hm : 0 < m) (h6 : 6 ∣ m) :
    2*m ≤ ∑ d ∈ m.divisors, d := by
  obtain ⟨u,rfl⟩ := h6
  have hu : 0 < u := by omega
  let s := ({u,2*u,3*u,6*u} : Finset ℕ)
  have hs : s ⊆ (6*u).divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    simp only [s,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact dvd_mul_left _ _
    · exact ⟨3,by ring⟩
    · exact ⟨2,by ring⟩
    · exact dvd_rfl
  have hh : ∑ d ∈ s, d ≤ ∑ d ∈ (6*u).divisors, d := Finset.sum_le_sum_of_subset_of_nonneg hs (by simp)
  have hsum : ∑ d ∈ s, d = 12*u := by
    dsimp [s]
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp; omega),sum_singleton]
    omega
  omega

lemma practical_scale {b j : ℕ} (hb : b=30 ∨ b=42 ∨ b=78) :
    Nat.IsPractical (b*5^j) := by
  have h6 : Nat.IsPractical 6 := A373687.practical_two_pow_mul_three_pow (a:=1) (by decide) 1
  have hb6 : 6 ∣ b := by rcases hb with rfl|rfl|rfl <;> decide
  have hbpos : 0 < b := by omega
  induction j with
  | zero =>
    rw [pow_zero,mul_one]
    rcases hb with rfl|rfl|rfl
    · exact A373687.practical_mul (n:=5) h6 (by decide) (by decide +kernel)
    · exact A373687.practical_mul (n:=7) h6 (by decide) (by decide +kernel)
    · exact A373687.practical_mul (n:=13) h6 (by decide) (by decide +kernel)
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    apply A373687.practical_mul ih (by decide)
    have h := sigma_multiple_six (m:=b*5^j) (by positivity) (dvd_mul_of_dvd_left hb6 _)
    have hh : 0 < 5^j := by positivity
    have hmin : 30 ≤ b := by omega
    nlinarith [Nat.mul_le_mul hmin (show 1 ≤ 5^j from hh)]

lemma large_representation {n : ℕ} (hn : 450 < n) :
    ∃ p i j : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+i^2+j^2 := by
  obtain ⟨e,m,hm,hlo,hhi⟩ := square_scale hn
  have hpos : 0 < m := by rcases hm with rfl|rfl|rfl <;> positivity
  have hpr : Nat.IsPractical m := by rcases hm with rfl|rfl|rfl <;> apply practical_scale <;> omega
  have hd6 : 6 ∣ m := by rcases hm with rfl|rfl|rfl <;> exact dvd_mul_of_dvd_left (by decide) _
  let : NeZero m := ⟨hpos.ne'⟩
  obtain ⟨x,y,hxy⟩ := square_moduli e m hm n
  obtain ⟨i,hi,his⟩ := short_square x
  obtain ⟨j,hj,hjs⟩ := short_square y
  have hbound : i^2+j^2 < n := by
    have hi2 := Nat.pow_le_pow_left hi 2
    have hj2 := Nat.pow_le_pow_left hj 2
    nlinarith
  have heq : ((i^2+j^2 : ℕ):ZMod m)=n := by push_cast; rw [his,hjs,hxy]
  have hmod := (ZMod.natCast_eq_natCast_iff ..).mp heq
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : i^2+j^2≤n)).mp hmod
  have htpos : 0 < t := by
    by_contra! hz
    have hz' : t=0 := by omega
    rw [hz',mul_zero] at ht
    omega
  have htlim : t ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      m*t ≤ n := by omega
      _ ≤ _ := by nlinarith only [hhi]
  have hpm := A373687.practical_mul hpr htpos (Nat.le_succ_of_le (htlim.trans (sigma_multiple_six hpos hd6)))
  exact ⟨m*t,i,j,Nat.mul_pos hpos htpos,hpm,by omega⟩
/-- The square case of Somu and Tran's Conjecture 14 (OEIS A373686). -/
theorem practical_plus_two_squares {n : ℕ} (hn : 0 < n) :
    ∃ p i j : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n=p+i^2+j^2 := by
  by_cases h : n ≤ 450
  · exact small_representation hn h
  · exact large_representation (by omega)
end A373686

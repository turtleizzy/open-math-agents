import RamifiedSignReversal
import PairSumFibers
import BinaryCubicValues

/-! A fixed progression of third coordinates giving locally integral binary
cubic equations for each normalized input on the opposite-residue branch. -/

namespace ThreeCubesResearch.RamifiedLocalShift
open Polynomial RamifiedCancellation

private theorem lift_unit {p : ℕ} [Fact p.Prime] {M : ℤ} (three : (3:ZMod p)≠0)
    (a b : ZMod p) (az : a≠0) (eqn : a^3+b^3=M) :
    ∃ x y : ℤ_[p], x^3+y^3=M := by
  let A : ℤ := a.val
  let B : ℤ := b.val
  let f : ℤ[X] := X^3+C (B^3-M)
  have aa : (A:ZMod p)=a := by simp [A]
  have bb : (B:ZMod p)=b := by simp [B]
  rw [←aa,←bb] at eqn
  obtain ⟨t,h,_⟩ := PairSumFibers.hensel_simple f A (by
    simp only [f,eval_add,eval_pow,eval_X,eval_C,Int.cast_add,Int.cast_sub,Int.cast_pow]
    linear_combination eqn) (by
    have der : f.derivative.eval A=3*A^2 := by simp only [f,derivative_add,derivative_C,add_zero,derivative_X_pow]; simp
    rw [der,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,aa]
    exact mul_ne_zero three (pow_ne_zero 2 az))
  exact ⟨t,B,by simp [f] at h; linear_combination h⟩

/-- At all primes other than 3, an affine residue representation suffices;
when both residue coordinates vanish, use (1,−1) in their place. -/
private theorem lift_pair {p : ℕ} [Fact p.Prime] {M : ℤ} (three : (3:ZMod p)≠0)
    (rep : ∃ a b : ZMod p, a^3+b^3=M) : ∃ x y : ℤ_[p], x^3+y^3=M := by
  obtain ⟨a,b,e⟩ := rep
  by_cases az : a=0
  · subst a; by_cases bz : b=0
    · subst b; apply lift_unit three 1 (-1) one_ne_zero
      simp at e; rw [←e]; ring
    · exact lift_unit three b 0 bz (by simpa using e)
  exact lift_unit three a b az e

private theorem two_values : ∀ m : ZMod 2, ∃ x y : ZMod 2, x^3+y^3=m := by decide +kernel
private theorem five_values : ∀ m : ZMod 5, ∃ x y : ZMod 5, x^3+y^3=m := by decide +kernel

/-- Everywhere locally integral for M congruent to 2 modulo 9 with any
representation by two cubes modulo 7. -/
theorem local_pair (M : ℤ) (nine : M≡2 [ZMOD 9])
    (seven : ∃ a b : ZMod 7, a^3+b^3=M) (p : ℕ) [prime : Fact p.Prime] :
    ∃ x y : ℤ_[p], x^3+y^3=M := by
  by_cases h3 : p=3
  · subst p
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 nine
    have Mk : M=2-9*k := by omega
    obtain ⟨x,hx⟩ := PairSumFibers.three_lift (M-1) (1-3*k) (by omega)
      ⟨k^2-k^3,by rw [Mk]; ring⟩
    exact ⟨x,1,by rw [hx]; push_cast; ring⟩
  have unit3 : (3:ZMod p)≠0 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq prime.out (by decide)).1 ((CharP.cast_eq_zero_iff (ZMod p) p 3).1 h))
  apply lift_pair unit3
  by_cases h7 : p=7
  · subst p; exact seven
  by_cases large : 11≤p
  · by_cases zero : (M:ZMod p)=0
    · exact ⟨0,0,by simp [zero]⟩
    have disc : BinaryCubicValues.discriminant (1:ZMod p) 0 0 1≠0 := by
      have h : (27:ZMod p)≠0 := by rw [show (27:ZMod p)=(3:ZMod p)^3 by ring]; exact pow_ne_zero _ unit3
      simpa [BinaryCubicValues.discriminant] using h
    obtain ⟨x,y,e⟩ := BinaryCubicValues.of_projective_root large disc zero
      (Or.inr ⟨-1,by unfold BinaryCubicValues.form; ring⟩)
    exact ⟨x,y,by simpa [BinaryCubicValues.form] using e⟩
  have P := prime.out
  have small : p=2 ∨ p=5 := by interval_cases p <;> norm_num at *
  rcases small with rfl|rfl
  · exact two_values _
  · exact five_values _

/-- Every third coordinate in this single integer progression passes every
local integral test for the same input. -/
theorem opposite_progression (u d w t : ℤ) (n3 : core u d w≡3 [ZMOD 9])
    (w3 : w≡2 [ZMOD 3]) (p : ℕ) [Fact p.Prime] : ∃ x y : ℤ_[p],
    x^3+y^3+(↑(w-7+21*t):ℤ_[p])^3=core (u:ℤ_[p]) d w := by
  let W := w-7+21*t
  let n := core u d w
  have cc : W^3≡1 [ZMOD 9] := by
    have e : W≡1 [ZMOD 3] := by change w%3=2 at w3; change W%3=1; dsimp [W]; omega
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 e
    have We : W=1-3*k := by omega
    exact Int.modEq_iff_dvd.2 ⟨k-3*k^2+3*k^3,by rw [We]; ring⟩
  have mod9 : n-W^3≡2 [ZMOD 9] := n3.sub cc
  have mod7 : ∃ a b : ZMod 7, a^3+b^3=n-W^3 := by
    refine ⟨5*((u:ZMod 7)+3*d),5*(6*(d:ZMod 7)-u),?_⟩
    have seven : (7:ZMod 7)=0 := by decide
    have wen : (W:ZMod 7)=w := by unfold W; push_cast; rw [seven,show (21:ZMod 7)=0 by decide]; ring
    rw [wen]; dsimp only [n,core]; push_cast
    have c : (125:ZMod 7)*27=1 := by decide
    linear_combination (d*(u^2-3*d*u+9*d^2):ZMod 7)*c
  obtain ⟨x,y,e⟩ := local_pair (n-W^3) mod9 (by simpa using mod7) p
  exact ⟨x,y,by dsimp [n,W,core] at e ⊢; push_cast at e ⊢; linear_combination e⟩

/-- Each rational affine representation gives an affine point on the standard
Mordell model of the binary cubic. -/
theorem binary_mordell (m a b : ℚ) (nonzero : m≠0) (rep : a^3+b^3=m) :
    a+b≠0 ∧ (36*m*(a-b)/(a+b))^2=(12*m/(a+b))^3-432*m^2 := by
  have sn : a+b≠0 := by
    intro eq; apply nonzero
    rw [←rep,show b= -a by linarith only [eq]]; ring
  refine ⟨sn,?_⟩
  rw [←rep]; field_simp; ring

/-- The locally admissible first shifted coordinate −5 at n=21 already
fails over the integers. Its residual 146 permits pair sums only 1 or 2. -/
theorem no_integer_at_21 : ¬∃ x y : ℤ, (21:ℤ)=x^3+y^3+(-5)^3 := by
  intro e
  obtain ⟨s,h,v,sn,mul,square,_⟩ := (RamifiedSignReversal.divisor_criterion 21 5 (by decide)).1 e
  norm_num at mul
  have hp : 0<h := by nlinarith [sq_pos_of_ne_zero sn,sq_nonneg v]
  have sp : 0<s := by
    by_contra! hn
    have m := mul_nonpos_of_nonpos_of_nonneg hn hp.le
    linarith only [mul,m]
  have bound : s≤8 := by
    by_contra! hn
    have cube : (9:ℤ)^3 ≤ s^3 := pow_le_pow_left₀ (by decide) (by omega) 3
    nlinarith [mul_nonneg sp.le (sq_nonneg v),congrArg (fun a : ℤ => s*a) square]
  interval_cases s <;> norm_num at mul square <;> try omega
  have hv : v^2=96 := by omega
  have a : -9≤v := by by_contra! z; nlinarith [mul_nonneg (show 0≤ -v-10 by omega) (show 0≤ -v+10 by omega)]
  have b : v≤9 := by by_contra! z; nlinarith [mul_nonneg (show 0≤ v-10 by omega) (show 0≤ v+10 by omega)]
  interval_cases v <;> norm_num at hv

end ThreeCubesResearch.RamifiedLocalShift

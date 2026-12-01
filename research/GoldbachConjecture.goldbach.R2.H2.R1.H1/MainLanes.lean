import Mathlib

/-!
# Simultaneous lower bounds for packed natural-number coefficients

A carry-free base expansion exposes each lane and each bit of that lane. Adding a
fixed bias in every lane lets one bitwise comparison check a common lower bound.
-/

namespace OMA.GoldbachMainTerm
open Finset

def laneWord (B N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range N, f i * B^i

theorem laneWord_succ (B N : ℕ) (f : ℕ → ℕ) :
    laneWord B (N+1) f = f 0 + B*laneWord B N (fun i => f (i+1)) := by
  rw [laneWord,laneWord,sum_range_succ',mul_sum]
  simp only [pow_zero,mul_one]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Reading a base digit recovers its coefficient when every coefficient fits. -/
theorem laneWord_get {B N : ℕ} {f : ℕ → ℕ} (hB : 0<B) (hf : ∀ i<N, f i<B)
    {i : ℕ} (hi : i<N) : (laneWord B N f / B^i) % B = f i := by
  induction N generalizing i f with
  | zero => omega
  | succ N ih =>
    rw [laneWord_succ]
    have h0 := hf 0 (by omega)
    cases i with
    | zero => simp [Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt h0,zero_add]
      exact ih (f:=fun i=> f (i+1)) (fun j hj => hf _ (by omega)) (by omega)

/-- Bit `k` of lane `i` is bit `width*i+k` in the packed word. -/
theorem laneWord_testBit {width N : ℕ} {f : ℕ → ℕ} (hf : ∀ i<N, f i<2^width)
    {i k : ℕ} (hi : i<N) (hk : k<width) :
    (laneWord (2^width) N f).testBit (width*i+k) = (f i).testBit k := by
  have h := congrArg (fun z : ℕ => z.testBit k) (laneWord_get (by positivity) hf hi)
  rw [Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow] at h
  simpa [hk,Nat.add_comm] using h

theorem laneWord_const (B N c : ℕ) :
    c*laneWord B N (fun _ => 1) = laneWord B N (fun _ => c) := by
  simp [laneWord,mul_sum]

theorem laneWord_add {B N : ℕ} (f g : ℕ → ℕ) :
    laneWord B N f + laneWord B N g = laneWord B N (fun i => f i+g i) := by
  simp [laneWord,add_mul,sum_add_distrib]

/-- Set guard bits after a common lane bias certify the lower bound in every lane. -/
theorem lane_guard (s N T : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i<N, f i<2^s) (hT : T≤2^s)
    (hguard :
      (laneWord (2^(s+1)) N f + (2^s-T)*laneWord (2^(s+1)) N (fun _ => 1)) &&&
        (2^s*laneWord (2^(s+1)) N (fun _ => 1)) =
          2^s*laneWord (2^(s+1)) N (fun _ => 1)) :
    ∀ i<N, T≤f i := by
  rw [laneWord_const,laneWord_const,laneWord_add] at hguard
  intro i hi
  have hH : 2^s<2^(s+1) := by
    rw [pow_succ]; have := Nat.two_pow_pos s; omega
  have hfit (j) (hj : j<N) : f j+(2^s-T)<2^(s+1) := by
    rw [pow_succ]; have := hf j hj; omega
  have hb := congrArg (fun v : ℕ => v.testBit ((s+1)*i+s)) hguard
  rw [Nat.testBit_and, laneWord_testBit hfit hi (by omega),
    laneWord_testBit (f := fun _ => 2^s) (fun _ _ => hH) hi (by omega),
    Nat.testBit_two_pow_self, Bool.and_true] at hb
  by_contra! hlt
  have hbelow : f i+(2^s-T)<2^s := by omega
  rw [Nat.testBit_lt_two_pow hbelow] at hb
  contradiction

end OMA.GoldbachMainTerm

#print axioms OMA.GoldbachMainTerm.laneWord_get
#print axioms OMA.GoldbachMainTerm.lane_guard

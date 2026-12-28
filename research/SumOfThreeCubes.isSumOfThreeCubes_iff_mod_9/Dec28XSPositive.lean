import Dec28XSCarryBound

/-! Sparse nonnegative cubes and cubes of bounded signed integers. -/
namespace ThreeCubesResearch.XS.Binary

open Finset

theorem Pile.zero (W : ℕ) : Pile 0 W :=
  ⟨ℕ,∅,id,by simp,by simp⟩

def Slice (v : ℤ) (K : ℕ) (l : ℤ) (W : ℕ) : Prop :=
  ∃ a : ℤ, -l≤a^3 ∧ a^3<2^(3*K) ∧ a ≡ v [ZMOD (2:ℤ)^K] ∧ Pile (v^3-a^3) W

theorem slice_bits (S : Finset ℕ) (K : ℕ) {l : ℤ} (hl : 0≤l) {W : ℕ}
    (hw : S.card^3≤W) : Slice (bits S) K l W := by
  refine ⟨bits (low S K),(neg_nonpos.mpr hl).trans (pow_nonneg (low_nonneg _ _) _),
    ?_,low_mod S K,?_⟩
  · rw [Nat.mul_comm,pow_mul]
    exact pow_lt_pow_left₀ (low_cap S K) (low_nonneg S K) (by decide)
  · obtain ⟨ι,A,f,e,h⟩ := cube_gap S K
    exact ⟨ι,A,f,e,h.trans hw⟩

theorem slice_bound {x y z n l : ℤ} {K N A B C : ℕ} (hn : ¬ Represented n)
    (low' : n+3*l<2^K) (high : -n<2^(3*K)) (h : (2:ℤ)^N ∣ x^3+y^3+z^3-n)
    (hx : Slice x K l A) (hy : Slice y K l B) (hz : Slice z K l C) :
    N < 3*K+2+(A+B+C) := by
  by_cases le : N<K
  · omega
  obtain ⟨a,la,ha,ea,pa⟩ := hx
  obtain ⟨b,lb,hb,eb,pb⟩ := hy
  obtain ⟨c,lc,hc,ec,pc⟩ := hz
  have g := ((ea.pow 3).add (eb.pow 3)).add (ec.pow 3)
  have d : (2:ℤ)^K ∣ a^3+b^3+c^3-n :=
    ((Int.modEq_iff_dvd.mpr ((pow_dvd_pow (2:ℤ) (le_of_not_gt le)).trans h)).trans g.symm).dvd
  have p : 0<a^3+b^3+c^3-n := by
    by_contra! np
    have small : |a^3+b^3+c^3-n|<2^K := abs_lt.mpr (by constructor <;> omega)
    exact hn ⟨a,b,c,sub_eq_zero.mp (Exchange.divisibility d small)⟩
  have lt : a^3+b^3+c^3-n<2^(3*K+2) := by
    rw [pow_add]
    omega
  apply ((pa.add pb).add pc).bound p lt
  convert h using 1
  ring

theorem positive_bound {n : ℤ} {k N : ℕ} (small : |n|<2^k) (hn : ¬ Represented n)
    (x y z : Finset ℕ) (h : (2:ℤ)^N ∣ bits x^3+bits y^3+bits z^3-n) :
    N < 3*k+2+(x.card^3+y.card^3+z.card^3) := by
  have := abs_lt.mp small
  apply slice_bound hn (l:=0) (by omega) _ h (slice_bits x k le_rfl le_rfl)
    (slice_bits y k le_rfl le_rfl) (slice_bits z k le_rfl le_rfl)
  have g := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show k≤3*k by omega)
  omega

def Light (v : ℤ) (k W : ℕ) : Prop :=
  |v|<2^k ∨ ∃ S : Finset ℕ, v=bits S ∧ S.card≤W

theorem Light.slice {v : ℤ} {k W : ℕ} (h : Light v k W) :
    Slice v (3*k+2) (2^(3*k)) (W^3) := by
  rcases h with h|⟨S,rfl,h⟩
  · have bound : |v^3|<2^(3*k) := by
      rw [abs_pow,Nat.mul_comm,pow_mul]
      exact pow_lt_pow_left₀ h (abs_nonneg _) (by decide)
    refine ⟨v,(abs_lt.mp bound).1.le,?_,Int.ModEq.refl _,?_⟩
    · exact (abs_lt.mp bound).2.trans_le (pow_le_pow_right₀ (by decide) (by omega))
    · rw [sub_self]
      exact Pile.zero _
  · exact slice_bits S _ (by positivity) (Nat.pow_le_pow_left h _)

theorem light_bound {n x y z : ℤ} {k N W : ℕ} (small : |n|<2^k) (hn : ¬ Represented n)
    (h : (2:ℤ)^N ∣ x^3+y^3+z^3-n)
    (hx : Light x k W) (hy : Light y k W) (hz : Light z k W) :
    N < 9*k+8+3*W^3 := by
  have g := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show k≤3*k by omega)
  have e := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show k≤3*(3*k+2) by omega)
  have := abs_lt.mp small
  have u := slice_bound hn (by rw [pow_add]; omega) (by omega) h hx.slice hy.slice hz.slice
  omega

#print axioms positive_bound
#print axioms light_bound
end ThreeCubesResearch.XS.Binary

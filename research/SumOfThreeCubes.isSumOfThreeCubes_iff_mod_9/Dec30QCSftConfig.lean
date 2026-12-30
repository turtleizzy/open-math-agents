import Dec30QCSftBase

/-! An elementary infinite choice of slopes controlling every extra prime. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

structure Rule (n b k : ℤ) : Prop where
  eq : 3*k=n*(1+n^2*b^3)
  three : (b:ZMod 3) = 2
  seven : (k:ZMod 7) ≠ 1

theorem possible (n b : ℤ) (hb : (b:ZMod 3) = 2) :
    3 ∣ n*(1+n^2*b^3) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  rw [hb]
  exact (by decide : ∀ i : ZMod 3, i*(1+i^2*2^3)=0) _

theorem good_seed (n : ZMod 7) :
    n*(1+n^2*2^3) ≠ 3 ∨ n*(1+n^2*5^3) ≠ 3 := by
  exact (by decide : ∀ i : ZMod 7, i*(1+i^2*2^3) ≠ 3 ∨ i*(1+i^2*5^3) ≠ 3) n

theorem seed (n : ℤ) (L : ℕ) :
    ∃ b k, Rule n b k ∧ (3:ℤ)*L < b := by
  suffices e : ∃ b : ℤ, 3*L < b ∧ (b:ZMod 3) = 2 ∧ (n:ZMod 7)*(1+n^2*b^3) ≠ 3 by
    obtain ⟨b,h,u,v⟩ := e
    obtain ⟨k,f⟩ := possible n b u
    refine ⟨b,k,⟨f.symm,u,?_⟩,h⟩
    intro t
    have g := congrArg (fun i : ℤ => (i:ZMod 7)) f
    push_cast at g
    exact v (by rwa [t,mul_one] at g)
  rcases good_seed n with h|h
  · refine ⟨2+21*L,by omega,?_,?_⟩
    · push_cast
      rw [show (21:ZMod 3)=0 by decide,zero_mul,add_zero]
    · push_cast
      rw [show (21:ZMod 7)=0 by decide,zero_mul,add_zero]
      exact h
  · refine ⟨5+21*L,by omega,?_,?_⟩
    · push_cast
      rw [show (21:ZMod 3)=0 by decide,zero_mul,add_zero]
      decide
    · push_cast
      rw [show (21:ZMod 7)=0 by decide,zero_mul,add_zero]
      exact h

theorem unbounded (hn : n ≠ 0) (L : ℕ) :
    ∃ b k, Rule n b k ∧ (L:ℤ) < |k| := by
  obtain ⟨b,k,c,t⟩ := seed n L
  have hb : 1 ≤ b := by omega
  have h₂ : 1 ≤ n^2 := by have := sq_pos_of_ne_zero hn; omega
  have h₃ : b ≤ b^3 := by
    nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ b^2+b by nlinarith)]
  have h : b ≤ 1+n^2*b^3 := by
    nlinarith [mul_nonneg (show 0 ≤ n^2-1 by omega) (show 0 ≤ b^3 by omega)]
  have a : b ≤ |n| * |1+n^2*b^3| := by
    have hu : 1 ≤ |n| := by have := abs_pos.mpr hn; omega
    exact (h.trans (le_abs_self _)).trans (le_mul_of_one_le_left (abs_nonneg _) hu)
  rw [←abs_mul,←c.eq,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at a
  exact ⟨b,k,c,by omega⟩

#print axioms seed
#print axioms unbounded

end Sft

end ThreeCubesResearch.QC

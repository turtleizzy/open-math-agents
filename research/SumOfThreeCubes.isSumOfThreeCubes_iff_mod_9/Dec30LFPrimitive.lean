import Dec30LFMultiply

/-! Removing all common integer factors from the tested directions. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


variable {p : ℕ}

omit [NeZero q] in
theorem Touch.divide (k : p.Prime) (h : Touch n B X ((p:ℤ) • V)) :
    ∃ D : ℕ, D ∣ B ∧ B ∣ p*D ∧ Touch n D X V := by
  have e (i : Fin 3) : (B:ℤ) ∣ (p:ℤ)*expr n X V i := by
    rw [←expr_mul]
    exact h i
  by_cases a : p ∣ B
  · obtain ⟨D,rfl⟩ := a
    refine ⟨D,dvd_mul_left _ _,dvd_rfl,?_⟩
    intro i
    have t := e i
    rw [Nat.cast_mul] at t
    exact (mul_dvd_mul_iff_left (by exact_mod_cast k.ne_zero : (p:ℤ) ≠ 0)).mp t
  refine ⟨B,dvd_rfl,dvd_mul_left _ _,?_⟩
  have z : IsCoprime (B:ℤ) (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using (k.coprime_iff_not_dvd.mpr a).symm
  exact fun i => z.dvd_of_dvd_mul_left (e i)

omit [NeZero q] in
theorem divide_all (h : ∀ B : ℕ, B ∣ q → ∀ V : Vec,
    Prim V → Touch n B X V → Close C q B X V) (d : B ∣ q) (t : Touch n B X V) :
    Close C q B X V := by
  generalize f : (sz V).natAbs = j
  induction j using Nat.strong_induction_on generalizing V B with
  | h j ih =>
    by_cases z : V = 0
    · subst V
      exact ⟨0,by simp [dot],by simp [sz]⟩
    by_cases g : Prim V
    · exact h B d V g t
    unfold Prim at g
    push Not at g
    obtain ⟨p,k,l⟩ := g
    choose W w using l
    have b : V = (p:ℤ) • W := funext w
    have nw : W ≠ 0 := by
      rintro rfl
      exact z (by simp [b])
    have small : (sz W).natAbs < j := by
      rw [←f,b,sc_sz,abs_of_nonneg (Int.natCast_nonneg _),Int.natAbs_mul,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (sz_pos nw).ne') k.one_lt
    rw [b] at t ⊢
    obtain ⟨D,u,v,y⟩ := t.divide k
    exact (ih _ small (B:=D) (V:=W) (u.trans d) y rfl).up v

#print axioms divide_all

end
end ThreeCubesResearch.LF

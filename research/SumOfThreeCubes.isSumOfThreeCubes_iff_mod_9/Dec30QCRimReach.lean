import Dec30QCRimForce

/-! Every supported multiple below the square-to-cube ratio retains the exact affine charge. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem reach (row : Row n T) (c : Growth T C) (h : Bound S a)
    (w : Supported S r) (hq : 0 < q) (u : Seven.parallel q v (T q))
    (s : cut C a*sz v^3*r < (q:ℤ)^2) :
    dot v (T (q*r))=dot v (T q) := by
  have p := cut_pos c.pos h.1
  have z := sz_nonneg v
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases e : r=1
    · simp [e]
    obtain ⟨m,p,k,t,d,y,l⟩ := w.split e
    have f : cut C a*sz v^3*m < (q:ℤ)^2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (by exact_mod_cast l.le : (m:ℤ) ≤ r) (by positivity)) s
    rw [k,← mul_assoc]
    exact (step row c hq t.pos y.pos (h.2 p d) f u).trans (ih _ l t f)

theorem bounded (e : Fit 2 a K) (z : Box 2 i v) :
    K*sz v^3 ≤ (2:ℤ)^(a+3*i) := by
  have y : K ≤ (2:ℤ)^a := (le_abs_self _).trans e.le
  have w := sz_nonneg v
  rw [pow_add,mul_comm 3 i,pow_mul]
  exact mul_le_mul y (pow_le_pow_left₀ w z.size _) (by positivity) (by positivity)

def Flow (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) := ∀ q r v i,
  Supported S q → Supported S r → Seven.parallel q v (T q) → Box 2 i v →
    (2:ℤ)^(a+3*i)*r < (q:ℤ)^2 → dot v (T (q*r))=dot v (T q)

theorem flow (row : Row n T) (s : Slow 1 3 T) (S : Finset ℕ) :
    ∀ᶠ a in atTop, Flow T S a := by
  obtain ⟨C,c⟩ := growth s
  obtain ⟨y,_,h⟩ := Bound.exists S 0
  have e := Local.fit Nat.prime_two (cut C y)
  filter_upwards [eventually_ge_atTop (cut C y).natAbs] with a ha
  intro q r v i g w u b l
  apply reach row c h w g.pos u
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (bounded (e.mono ha) b) (by positivity)) l

#print axioms reach
#print axioms flow
end
end Rim

end ThreeCubesResearch.QC

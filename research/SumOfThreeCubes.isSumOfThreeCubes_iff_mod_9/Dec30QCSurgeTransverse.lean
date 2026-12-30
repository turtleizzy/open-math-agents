import Dec30QCSurgeScope

/-! A large divisor carrying a small rational point makes its gradient a short observation in the same strip. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

set_option exponentiation.threshold 710000 in
theorem Scope.witness (e : Scope n T b h) (a : Box 2 (7*h) A)
    (l : 2^(59*h) ≤ d) (u : d ≤ 2^(60*h)) (k : d ∣ full b)
    (m : ∀ i, (d:ℤ) ∣ A i-D*T (full b) i) :
    Patch.Wave T (b^2) d (Grad A) := by
  have p := e.size
  have r := e.window.hp
  have v : b^2 ≤ 2^h :=
    (le_self_pow₀ r (by decide : (700000:ℕ) ≠ 0)).trans e.log
  have x : b^2 < d := v.trans_lt ((Nat.pow_lt_pow_right (by decide) (by omega : h < 59*h)).trans_le l)
  have z := e.room
  have y : d ≤ 2^((b^2)^3) := u.trans (Nat.pow_le_pow_right (by decide)
    ((by omega : 60*h ≤ b^2).trans (le_self_pow₀ r (by decide))))
  refine ⟨x,y,⟨D^2,?_⟩,?_⟩
  · have w : Near d 1 A (D • T d) := by
      apply Near.of_dvd
      intro i
      rw [pow_one,Pi.smul_apply,smul_eq_mul,
        show A i-D*T d i=A i-D*T (full b) i+D*(T (full b) i-T d i) by ring]
      exact dvd_add (m i) (dvd_mul_of_dvd_right
        (e.row.compatible _ _ (r.trans x) (Nat.lcmUpto_pos _) k i) _)
    intro i
    simpa only [Grad,Pi.smul_apply,smul_eq_mul,mul_pow,pow_one] using w.grad.dvd i
  have g : (↑(b^2:ℕ):ℤ)^700000 ≤ (2:ℤ)^h := by exact_mod_cast e.log
  have low : (2:ℤ)^(59*h) ≤ d := by exact_mod_cast l
  apply (mul_le_mul g (pow_le_pow_left₀ (sz_nonneg _) a.grad.size 3) (pow_nonneg (sz_nonneg _) _)
    (by positivity)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) low 2)
  push_cast
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem Scope.transverse (e : Scope n T b h) (x : Patch.Wave T (b^2) r W)
    (y : Patch.Wave T (b^2) j V) (a : Box 2 (7*h) A)
    (z : polar (cross W V) A ≠ 0) (k : q ∣ full b)
    (m : ∀ i, (q:ℤ) ∣ A i-D*T (full b) i) : q ≤ 2^(60*h) := by
  by_contra! bad
  obtain ⟨d,g,l,u⟩ := e.divisor k bad
  have s := e.witness a l u (g.trans k) (D:=D) (fun i => (Int.ofNat_dvd.mpr g).trans (m i))
  exact z (e.flat x y s).1

#print axioms Scope.witness
#print axioms Scope.transverse
end
end Surge

end ThreeCubesResearch.QC

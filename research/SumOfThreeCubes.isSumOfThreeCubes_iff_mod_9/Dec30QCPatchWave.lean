import Dec30QCPatchRigid

/-! Strip of moduli admitting gradient-line observables smaller than critical by a fixed logarithmic power. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

variable {u : Vec}

structure Window (n : ℤ) (T : ℕ → Vec) (h : ℕ) : Prop where
  big : 100000 ≤ h
  row : Row n T
  growth : ∀ q : ℕ, h < q → sz (T q)^3 ≤ (h:ℤ)*q^4
  cost : 10*n.natAbs^2 ≤ h
  nc : ∀ z : ℤ, z^3 ≠ n

structure Wave (T : ℕ → Vec) (h q : ℕ) (u : Vec) : Prop where
  low : h < q
  high : q ≤ 2^(h^3)
  line : Seven.parallel q u (T q)
  tiny : (h:ℤ)^700000*sz u^3 ≤ (q:ℤ)^2

theorem Window.hp (b : Window n T h) : 0 < h := by have := b.big; omega
theorem Window.one (b : Window n T h) : (1:ℤ) ≤ h := by exact_mod_cast b.hp

set_option exponentiation.threshold 710000 in
theorem Wave.brief (e : Wave T h q u) (b : Window n T h) : Brief (h^51000) q u := by
  have h1 : (18:ℤ)^3 < h :=
    (show (18:ℤ)^3 < 100000 by decide).trans_le (by exact_mod_cast b.big)
  have p : (18:ℤ)^3*(↑(h^51000:ℕ):ℤ)^13 < (h:ℤ)^700000 := by
    rw [Nat.cast_pow,← pow_mul]
    exact (mul_lt_mul_of_pos_right h1 (pow_pos (by omega : (0:ℤ) < h) _)).trans_le
      ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ b.one (by decide)))
  by_cases u0 : u=0
  · have v := e.low
    have y : (0:ℤ) < q := by omega
    unfold Brief
    rw [u0,show sz 0=0 by simp [sz]]
    simpa using (sq_pos_of_pos y)
  · exact (mul_lt_mul_of_pos_right p (pow_pos (sz_pos u0) 3)).trans_le e.tiny

theorem Window.envelope (b : Window n T h) : (h:ℤ) ≤ (2:ℤ)^(h^3) := by
  have u := le_self_pow₀ (show 1 ≤ h from b.hp) (by decide : (3:ℕ) ≠ 0)
  exact_mod_cast u.trans (Nat.lt_two_pow_self (n:=h^3)).le

theorem Wave.height (e : Wave T h q u) (b : Window n T h) :
    sz u ≤ ((2:ℤ)^(h^3))^8 ∧ |dot u (T q)| ≤ ((2:ℤ)^(h^3))^8 := by
  let P := (2:ℤ)^(h^3)
  have k := b.envelope
  have w : (3:ℤ) ≤ P := ((show (3:ℤ) ≤ 100000 by decide).trans
    (by exact_mod_cast b.big : (100000:ℤ) ≤ h)).trans k
  have y : (q:ℤ) ≤ P := by unfold P; exact_mod_cast e.high
  have ul := ((e.brief b).size (pow_pos b.hp _)).trans
    (pow_le_pow_left₀ (by positivity) y 2)
  have v : sz (T q) ≤ P^5 := by
    have p := sz_nonneg (T q)
    by_cases z : sz (T q)=0
    · rw [z]
      unfold P; positivity
    apply (le_self_pow₀ (by omega : (1:ℤ) ≤ sz (T q)) (by decide : (3:ℕ) ≠ 0)).trans
    apply (b.growth _ e.low).trans
    rw [pow_succ' P 4]
    exact mul_le_mul k (pow_le_pow_left₀ (by positivity) y _) (by positivity)
      (by unfold P; positivity)
  refine ⟨ul.trans (pow_le_pow_right₀ (b.one.trans k) (by decide)),?_⟩
  apply (Seven.dot_le _ _).trans
  change _ ≤ P^8
  rw [show P^8=P*P^2*P^5 by ring]
  have := sz_nonneg u
  have := sz_nonneg (T q)
  have p : 0 ≤ P := by omega
  gcongr

#print axioms Wave.brief
#print axioms Wave.height

end
end Patch

end ThreeCubesResearch.QC

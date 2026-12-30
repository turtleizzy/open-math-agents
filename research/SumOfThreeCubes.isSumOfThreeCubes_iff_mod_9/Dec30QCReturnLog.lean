import Dec30QCReturnThin

/-! Absorb the logarithmic loss into one power of the modulus on explicit strips. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem small_square (e : 4 ≤ a) : a^2 ≤ 2^a := by
  induction a, e using Nat.le_induction with
  | base => decide
  | succ a e h =>
    rw [pow_succ 2 a]
    nlinarith

set_option exponentiation.threshold 710000 in
theorem Good.log (g : Good n T p a) : (a:ℤ)^700000 ≤ (p:ℤ)^a := by
  let j := a / 700000
  have h := g.huge
  have z : 1400000 ≤ j := by unfold j; omega
  have y : a ≤ j^2 := by
    have l : a ≤ 700000*(j+1) := by unfold j; omega
    nlinarith
  have e := y.trans (small_square (by omega))
  have b := Nat.pow_le_pow_left e 700000
  rw [← pow_mul] at b
  exact_mod_cast (b.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold j; omega :
    j*700000 ≤ a))).trans (Nat.pow_le_pow_left g.prime.two_le _)

set_option exponentiation.threshold 710000 in
theorem Good.shrink (g : Good n T p a) (x : v ≠ 0)
    (h : Box p j v) (s : j*3 ≤ a)
    (l : Seven.parallel (p^a) v (atDepth T p a)) :
    Thin T p a v := by
  have q := sz_pos x
  refine ⟨g.window.hp,x,l,?_⟩
  rw [sq]
  apply mul_le_mul g.log _ (by positivity) (by positivity)
  apply (pow_le_pow_left₀ q.le h.size 3).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast g.prime.one_lt.le) s

#print axioms Good.log
#print axioms Good.shrink
end
end Return

end ThreeCubesResearch.QC

import Dec30QCLocalGuard

/-! Short observations respect all vanishing coordinates of the local point. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

set_option exponentiation.threshold 710000 in
theorem to_wave (e : Thin T p j v) (g : Guard n T p a) (s : a ≤ j) (r : j ≤ a^2) :
    Patch.Wave T a (p^j) v := by
  have z : p ≤ 2^a := g.small.trans Nat.lt_two_pow_self.le
  refine ⟨g.low s,?_,e.line,?_⟩
  · apply (Nat.pow_le_pow_left z j).trans
    rw [← pow_mul,pow_succ']
    exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ r)
  · rw [Nat.cast_pow]
    have := sz_pos e.nz
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast s : (a:ℤ) ≤ j) _) (by positivity)).trans e.tiny
set_option exponentiation.threshold 710000 in
theorem Guard.log (g : Guard n T p a) : (a:ℤ)^700000 ≤ (p:ℤ)^a := by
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
theorem Guard.shrink (g : Guard n T p a) (x : v ≠ 0)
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

#print axioms Guard.log
#print axioms Guard.shrink
theorem short_zero (v0 : Thin T p a v) (hp : p.Prime) (ha : 3 ≤ a)
    (j : Fin 3) (z : Vanish T p j) : v j=0 := by
  obtain ⟨x,h⟩ := v0.line
  have d := h j
  rw [Nat.cast_pow] at d
  exact (v0.box hp j).cut (by omega : a-a/3 < a) ((dvd_sub_left
    (dvd_mul_of_dvd_right (dvd_pow (z _) (by decide : (2:ℕ) ≠ 0)) x)).mp d)

#print axioms short_zero

end
end Local

end ThreeCubesResearch.QC

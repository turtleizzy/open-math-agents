import Dec30QCLocalShort

/-! A tracked primitive direction gives the more general rational recovery data. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

set_option exponentiation.threshold 710000 in
theorem brief (e : Thin T p a v) (g : Guard n T p a) (s : a ≤ j)
    (k : sz W ≤ a*sz v) : Patch.Brief a (p^j) W := by
  have h1 : (18:ℤ)^3 < a :=
    (show (18:ℤ)^3 < 100000 by decide).trans_le (by exact_mod_cast g.window.big)
  have u : (18:ℤ)^3*(a:ℤ)^16 < (a:ℤ)^700000 := by
    exact (mul_lt_mul_of_pos_right h1 (pow_pos (by omega : (0:ℤ) < a) _)).trans_le
      ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ g.window.one (by decide)))
  have y := sz_pos e.nz
  unfold Patch.Brief
  rw [Nat.cast_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sz_nonneg W) k 3)
    (by positivity))
  rw [mul_pow,← mul_assoc,mul_assoc ((18:ℤ)^3),← pow_add]
  exact (mul_lt_mul_of_pos_right u (by positivity : 0 < sz v^3)).trans_le
    (e.tiny.trans (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast g.prime.one_lt.le) s) 2))

theorem step (e : Thin T p a v) (g : Guard n T p a) (s : a ≤ j)
    (k : sz W ≤ a*sz v) (l : Seven.parallel (p^j) W (atDepth T p j)) :
    dot W (atDepth T p (j+1))=dot W (atDepth T p j) := by
  unfold atDepth
  rw [pow_succ]
  exact (brief e g s k).freeze g.window.row (g.low s) g.window.growth l g.prime.pos
    (g.small.trans (Nat.le_self_pow (by decide) _))

theorem freeze (e : Thin T p a v) (g : Guard n T p a) :
    dot v (atDepth T p (a+1))=dot v (atDepth T p a) :=
  step e g le_rfl (le_mul_of_one_le_left (sz_nonneg v) g.window.one) e.line

theorem hold (e : Thin T p a v) (g : Guard n T p a) (s : a ≤ j) (k : sz W ≤ sz v)
    (t : Track p j W (atDepth T p j)) :
    dot W (atDepth T p j)=dot W (atDepth T p a) := by
  induction j, s using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    have d := t.transfer (deeper g.window.row g.prime (by omega : j ≤ j+1)).symm (by omega)
    have szn : sz (n • W) ≤ a*sz v := by
      rw [sc_sz]
      exact mul_le_mul g.abs k (sz_nonneg _) (by positivity)
    have m := step e g l szn (d.parallel (level g.window.row g.prime j))
    rw [swap_dot,swap_dot _ (atDepth T p j),MeshContact.dot_scale,MeshContact.dot_scale] at m
    rw [swap_dot, mul_left_cancel₀ g.nn m, swap_dot]
    exact ih d

#print axioms freeze
#print axioms hold

theorem guide (e : Core T p a W) (g : Guard n T p a) (s : a ≤ j)
    (h : Track p j W (atDepth T p j)) :
    Guide n (dot W (atDepth T p a)) p j (4*a) W (atDepth T p j) := by
  have w := e.box g.prime
  have h1 := g.huge
  have y := h.transfer (deeper g.window.row g.prime s).symm s
  obtain ⟨v,x,k⟩ := e.size
  have m := hold x g s k h
  have d := level g.window.row g.prime j
  exact ⟨g.nn,g.fn.mono (by omega),(w.dot (g.box le_rfl)).mono (by omega),w.mono (by omega),
    g.window.nc,fun i z => g.zero e.unit.choose_spec y i z j,e.unit,d,m,by rw [← m];exact h.match_grad d⟩

theorem advance (e : Core T p a W) (g : Guard n T p a) (u : Guard n T p b)
    (s : 6*a ≤ b) (h : Track p b W (atDepth T p b)) : Thin T p b (n • W) :=
  u.shrink (smul_ne_zero g.nn e.nz) ((e.box g.prime).scale g.fn) (by omega)
    (h.parallel (level g.window.row g.prime b))

#print axioms guide
#print axioms advance
end
end Local

end ThreeCubesResearch.QC

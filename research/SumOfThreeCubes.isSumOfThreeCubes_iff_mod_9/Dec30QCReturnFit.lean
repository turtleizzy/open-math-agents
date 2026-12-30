import Dec30QCReturnSeparation
import Dec30AxesReduce

/-! Explicit prime-power height accounting and loss of precision when removing a small factor. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Fit (p h : ℕ) (x : ℤ) : Prop where
  prime : p.Prime
  le : |x| ≤ (p:ℤ)^h

theorem Fit.pp (g : Fit p i x) : (1:ℤ) < p := by exact_mod_cast g.prime.one_lt

theorem Fit.mono (g : Fit p i x) (e : i ≤ j) : Fit p j x :=
  ⟨g.prime,g.le.trans (pow_le_pow_right₀ g.pp.le e)⟩

theorem Fit.reduce (g : Fit p i x) (e : |y| ≤ |x|) : Fit p i y :=
  ⟨g.prime,e.trans g.le⟩

theorem Fit.neg (g : Fit p i x) : Fit p i (-x) := g.reduce (by simp)

theorem Fit.mul (g : Fit p i x) (e : Fit p j y) : Fit p (i+j) (x*y) :=
  ⟨g.prime,by rw [abs_mul,pow_add];exact mul_le_mul g.le e.le (abs_nonneg _) (by positivity)⟩

theorem Fit.pow (g : Fit p i x) (k : ℕ) : Fit p (i*k) (x^k) :=
  ⟨g.prime,by rw [abs_pow,pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) g.le _⟩

theorem Fit.add (g : Fit p i x) (e : Fit p j y) : Fit p (max i j+1) (x+y) := by
  refine ⟨g.prime,?_⟩
  apply ((abs_add_le _ _).trans (add_le_add (g.mono (le_max_left i j)).le
    (e.mono (le_max_right i j)).le)).trans
  rw [← two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast g.prime.two_le) (by positivity)

theorem Fit.sub (g : Fit p i x) (e : Fit p j y) : Fit p (max i j+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact g.add e.neg

theorem Fit.cut (g : Fit p i x) (s : i < j) (e : (p:ℤ)^j ∣ x) : x=0 :=
  MeshSharp.zero_of_small_dvd e (g.le.trans_lt (pow_lt_pow_right₀ g.pp s))

theorem Fit.cancel (g : Fit p i x) (nx : x ≠ 0) (s : i+k ≤ j)
    (d : (p:ℤ)^j ∣ x*y) : (p:ℤ)^k ∣ y := by
  rw [← Nat.cast_pow]
  apply Axes.cancel_prime g.prime (show p^i=p^i from rfl) rfl nx
  · rw [Nat.cast_pow];exact g.le
  · rw [← pow_add,Nat.cast_pow]
    exact (pow_dvd_pow _ s).trans d

theorem Fit.lit (hp : p.Prime) (e : |x| ≤ 16) : Fit p 4 x :=
  ⟨hp,e.trans (by exact_mod_cast (show 16 ≤ p^4 from Nat.pow_le_pow_left hp.two_le 4))⟩

#print axioms Fit.cancel
#print axioms Fit.cut

end
end Return

end ThreeCubesResearch.QC

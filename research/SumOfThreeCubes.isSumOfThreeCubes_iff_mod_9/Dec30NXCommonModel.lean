import Dec30NXCommonProduct

/-! A finite congruence model for many fixed coefficients sharing one cube root. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {m n h : ℤ} {B C R S : Eis}

theorem star_cong (e : EqE m R S) : EqE m (star R) (star S) := by
  exact ⟨e.re.add (e.im.mul_left (-1)),e.im.neg⟩

theorem aim_transfer (e : Aim m B h R) (p : EqE m R S) (q : EqE m B C) :
    Aim m C h S :=
  ((p.norm.symm.mul_left h).trans e).trans (q.mul ((star_cong p).pow 2)).mark'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Data (n m : ℤ) (U : ι → Eis) (Z W : Eis) (z : ℤ) (R : ι → Eis) (goal : ι → ℤ) : Prop where
  root : Bound m 2 z
  norm : Bound m 1 Z.norm
  factor : EqE m Z (whole R*W)
  mark_one : (1:ℤ) ≡ mark (whole U*Z) [ZMOD m]
  eqn : z^3 ≡ n-(whole U*Z).norm [ZMOD m]
  start : Image m n W
  unit : ∀ i, IsCoprime (R i).norm m
  image : ∀ i, Image m n (R i)
  aim : ∀ i, Aim m (others U i*Z) (goal i) (R i)

def Model (n m : ℤ) (U : ι → Eis) (goal : ι → ℤ) : Prop :=
  ∃ Z W : Eis, ∃ z : ℤ, ∃ R : ι → Eis, Data n m U Z W z R goal

theorem Model.one (n : ℤ) (U : ι → Eis) (goal : ι → ℤ) : Model n 1 U goal := by
  have b (i : ℕ) (a : ℤ) : Bound 1 i a := fun _ hp d =>
    ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one d)).elim
  have w (a b : ℤ) : a ≡ b [ZMOD 1] := Int.modEq_iff_dvd.mpr (one_dvd _)
  exact ⟨0,1,0,fun _ => 1,b _ _,b _ _,⟨w _ _,w _ _⟩,w _ _,w _ _,image_one _ _,
    fun _ => isCoprime_one_right,fun _ => image_one _ _,fun _ => w _ _⟩

#print axioms aim_transfer
#print axioms Model.one

end Common

end ThreeCubesResearch.NX

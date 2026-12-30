import Dec30NXAGapParity
import Dec30NXAGapCRT

/-! Combining genuine rational points, the forced pole, and the small-prime exclusions. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

variable {x y z : ℚ} {n p u v w a c t k : ℤ} {H : ℕ}

theorem pole (j : 2∣n) (l : DyadicNorm.TwoClass p) (o : ¬2∣p) (r : 4*n=1-p^2)
    (e : NormAtTwo.form u v w=p) (f : x^3+y^3+z^3=n) (d : x+y=1) : 2∣z.den := by
  by_contra h
  have g : IsCoprime x.num (x.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
  have i : ¬(2:ℤ)∣z.den := by exact_mod_cast h
  apply pair_cleared (c:=z.num) g j i _ l o r e
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num]
  rw [show y=1-x by linear_combination d] at f
  linear_combination (x.den:ℚ)^2*(z.den:ℚ)^3*f

def Properties (H : ℕ) (n : ℤ) : Prop :=
  n%9=6 ∧ n%8=2 ∧
  (∀ q : ℕ, q.Prime → 3<q → q≤H → Stops n q) ∧
  (∀ j : ℕ, ∃ x y z : ℚ, x^3+y^3+z^3=n ∧ x+y=1 ∧ 2^j∣z.den) ∧
  ∀ x y z : ℚ, x^3+y^3+z^3=n → x+y=1 → 2∣z.den

theorem make (h : p=P a c t k) (s : Suitable H p) (r : 4*n=1-p^2)
    (d : n%9=6) (f : n%8=2) : Properties H n := by
  have g : ¬2∣p := by have := s.2.1;omega
  exact ⟨d,f,s.obstruction r,tower (h.trans (pair a c t k)) g r,
    fun _ _ _ => pole (by omega) (.inl s.1) g r ((norm a c t k).trans h.symm)⟩

theorem Properties.unique (s : Properties H n) {h : ℤ}
    (e : ¬Large H h) : Local n h ↔ h=1 := by
  constructor
  · intro u
    apply u.unique s.1 s.2.1
    intro q hp v d
    exact s.2.2.1 q hp v (le_of_not_gt fun w => e ⟨q,hp,w,d⟩)
  rintro rfl
  exact (one s.1).local_test

theorem Properties.large (s : Properties H n) {x y z : ℤ}
    (e : z^3+x^3+y^3=n) : Large H (x+y) := by
  by_contra h
  have d := (s.unique h).mp (of_triple e)
  have f : x^3+y^3+z^3=n := by linear_combination e
  have b := s.2.2.2.2 x y z (by exact_mod_cast f) (by exact_mod_cast d)
  simp at b

#print axioms make
#print axioms Properties.large

end AGap

end ThreeCubesResearch.NX

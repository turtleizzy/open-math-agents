import Dec30HACrossing

/-! A finite grid suffices for recovery if the small lifts for each fixed row are unique at all edge moduli. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

open SumOfThreeCubes

theorem recover {R : ℕ → ℕ → Vec} (row : ∀ i < m, Row n (R i))
    (g : GoodGrid m p) (L : ℕ) (P : Vec → Prop)
    (size : ∀ X, P X →
      (cost m p:ℤ)^4*(3*sz X^3+|n|) < (((2:ℤ)^L)^m * ((2:ℤ)^L)^m)^2)
    (cover : ∀ x, Cell (L+1) m x → ∃ i < m,
      ∃ X, P X ∧ Hit n (R i) (modGrid m L p x x) X)
    (unique : ∀ x y, Near m x y → ∀ i < m, ∀ X Y,
      P X → P Y → Hit n (R i) (modGrid m L p x y) X →
      Hit n (R i) (modGrid m L p x y) Y → X = Y) : IsSumOfThreeCubes n := by
  obtain ⟨i,_,x,y,_,_,co,Z,h,b,c⟩ := common row g L P cover unique
  have d := common_size b c co
  have w (x : Point) :
      ((2:ℤ)^L)^m ≤ (cost m p:ℤ)*modGrid m L p x x := by
    exact_mod_cast g.lower (L:=L) (identical x m)
  have t : cube Z-n=0 := by
    by_contra nz
    have a := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr d)
    have k := size Z h
    have u := mul_le_mul (w x) (w y) (by positivity) (by positivity)
    have j := pow_le_pow_left₀ (by positivity) u 2
    rw [show ((cost m p:ℤ)*modGrid m L p x x*((cost m p:ℤ)*modGrid m L p y y))^2 =
        (cost m p:ℤ)^4*((modGrid m L p x x:ℤ)*modGrid m L p y y)^2 by ring] at j
    exact k.not_ge (j.trans (mul_le_mul_of_nonneg_left (a.trans (error_upper Z n)) (by positivity)))
  exact ⟨Z 0,Z 1,Z 2,(sub_eq_zero.mp t).symm⟩

#print axioms recover

end
end ThreeCubesResearch.HA

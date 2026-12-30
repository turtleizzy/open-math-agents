import Dec30HAGridMod
import Dec30LCHit

/-! Replacing a covering by several rows with one point that works at two coprime moduli. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

theorem common {R : ℕ → ℕ → Vec} (row : ∀ i < m, Row n (R i))
    (g : GoodGrid m p) (L : ℕ) (P : Vec → Prop)
    (cover : ∀ x, Cell (L+1) m x → ∃ i < m,
      ∃ X, P X ∧ Hit n (R i) (modGrid m L p x x) X)
    (unique : ∀ x y, Near m x y → ∀ i < m, ∀ X Y,
      P X → P Y → Hit n (R i) (modGrid m L p x y) X →
      Hit n (R i) (modGrid m L p x y) Y → X = Y) :
    ∃ i < m, ∃ x y, Cell (L+1) m x ∧ Cell (L+1) m y ∧
      (modGrid m L p x x).Coprime (modGrid m L p y y) ∧
      ∃ X, P X ∧ Hit n (R i) (modGrid m L p x x) X ∧ Hit n (R i) (modGrid m L p y y) X := by
  choose! c h v b t using cover
  have e (x y) (a : Cell (L+1) m x) (d : Cell (L+1) m y)
      (k : c x = c y) (s : Near m x y) : v x = v y := by
    apply unique x y s (c x) (h x a) _ _ (b x a) (b y d)
    · exact Hit.down (row _ (h x a)) (t x a) (g.pos ..) (modGrid_dvd ..)
    rw [k,modGrid_comm]
    exact Hit.down (row _ (h y d)) (t y d) (g.pos ..) (modGrid_dvd ..)
  obtain ⟨i,u,x,y,a,d,r,z,l,j,o⟩ := crossing (by omega : 0 < L+1) c v h e
  refine ⟨i,u,x,y,a,d,g.disjoint u l (by omega),v x,b x a,?_,?_⟩
  · rw [←r];exact t x a
  rw [←z,o];exact t y d

theorem common_size (x : Hit n T q X) (y : Hit n T r X) (co : q.Coprime r) :
    ((q:ℤ)*r)^2 ∣ cube X-n := by
  have l : IsCoprime (q:ℤ) (r:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using co
  rw [mul_pow]
  exact l.pow.mul_dvd x.target y.target

theorem error_upper (X : Vec) (n : ℤ) : |cube X-n| ≤ 3*sz X^3+|n| := by
  have w (j : Fin 3) : |X j^3| ≤ sz X^3 := by
    rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (coord _ _) _
  apply (abs_sub _ _).trans
  apply add_le_add_left
  unfold cube
  apply (abs_add_le _ _).trans
  linarith only [w 0,w 1,w 2,abs_add_le (X 0^3) (X 1^3)]

#print axioms common
#print axioms common_size

end
end ThreeCubesResearch.HA

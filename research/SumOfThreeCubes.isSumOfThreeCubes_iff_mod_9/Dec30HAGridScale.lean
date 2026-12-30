import Dec30HAPoleGrid

/-! Turning the pole and complementary block estimates into height scales. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

variable {f : ℕ → Anchor n}

theorem PoleGrid.edge (h : PoleGrid m f p) (a : 2 ≤ m) (u : i < m) (s : Near m x y) :
    ((2:ℤ)^L)^(2*m+1) ≤ (cost m p:ℤ)^3 *
      (((min (outer m L p i x y ^ 2) (block m L (p i) x y)):ℕ):ℤ) *
      (modGrid m L p x y:ℤ)^2 := by
  suffices e : (2^L)^(2*m+1) ≤ (cost m p)^3 *
      min (outer m L p i x y ^ 2) (block m L (p i) x y) *
      modGrid m L p x y ^ 2 by exact_mod_cast e
  have w := h.wide (L:=L) u s
  have d : 2^L ≤ cost m p*outer m L p i x y := by
    apply le_trans _ w
    exact Nat.le_self_pow (by omega) _
  have b : 2^L ≤ cost m p * min (outer m L p i x y ^ 2) (block m L (p i) x y) := by
    rcases min_choice (outer m L p i x y ^ 2) (block m L (p i) x y) with e|e <;> rw [e]
    · exact d.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    exact h.large u s
  have v := Nat.mul_le_mul b (Nat.pow_le_pow_left (h.good.lower (L:=L) s) 2)
  rw [show 2*m+1=1+m*2 by omega,pow_add,pow_one,pow_mul]
  exact v.trans_eq (by ring)

theorem PoleGrid.endpoint (h : PoleGrid m f p) (u : i < m) (L) (x : Point) :
    (2^L)^(m+(m-1)) ≤ cost m p ^ 2 *
      (modGrid m L p x x * outer m L p i x x) := by
  rw [pow_add]
  exact (Nat.mul_le_mul (h.good.lower (L:=L) (identical x m))
    (h.wide u (identical x m))).trans_eq (by ring)

theorem PoleGrid.ends (h : PoleGrid m f p) (a : 2 ≤ m) (u : i < m) (L) (x y : Point) :
    ((2:ℤ)^L)^(2*m+1) ≤ (cost m p:ℤ)^4 *
      ((modGrid m L p x x:ℤ) * outer m L p i x x *
       ((modGrid m L p y y:ℤ) * outer m L p i y y)) := by
  have e := Nat.mul_le_mul (h.endpoint u L x) (h.endpoint u L y)
  rw [←pow_add] at e
  have k := (Nat.pow_le_pow_right (Nat.two_pow_pos L)
    (show 2*m+1 ≤ m+(m-1)+(m+(m-1)) by omega)).trans e
  have w : (2^L)^(2*m+1) ≤ cost m p^4 *
      (modGrid m L p x x * outer m L p i x x *
       (modGrid m L p y y * outer m L p i y y)) := k.trans_eq (by ring)
  exact_mod_cast w

#print axioms PoleGrid.edge
#print axioms PoleGrid.ends

end
end ThreeCubesResearch.HA

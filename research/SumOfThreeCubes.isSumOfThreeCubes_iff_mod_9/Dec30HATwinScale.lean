import Dec30HATwin

/-! Descent to the unused part of the opposite modulus recovers the full scale of the lower bound. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

variable {f : ℕ → Anchor n}
theorem Twin.edge (h : Twin m f p) (a : 2 ≤ m) (u : i < m) (s : Near m x y) :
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
  have v := Nat.mul_le_mul b (Nat.pow_le_pow_left (h.lower (L:=L) s) 2)
  rw [show 2*m+1=1+m*2 by omega,pow_add,pow_one,pow_mul]
  exact v.trans_eq (by ring)

theorem Twin.endpoint (h : Twin m f p) (u : i < m) (L) (x : Point) :
    (2^L)^(m+(m-1)) ≤ cost m p ^ 2 *
      (modGrid m L p x x * outer m L p i x x) := by
  rw [pow_add]
  exact (Nat.mul_le_mul (h.lower (L:=L) (identical x m))
    (h.wide u (identical x m))).trans_eq (by ring)

theorem Twin.unique (h : Twin m f p) (d : 2 ≤ m) :
    ∃ E : ℤ, 0 < E ∧ ∀ {L : ℕ} {x y : Point} {i : ℕ} {X Y : Vec},
      i < m → Near m x y →
      Hit n (f i).points (modGrid m L p x y) X →
      Hit n (f i).points (modGrid m L p x y) Y →
      E*(1+sz X)^2 < ((2:ℤ)^L)^(2*m+1) →
      E*(1+sz Y)^2 < ((2:ℤ)^L)^(2*m+1) → X = Y := by
  choose C a l using fun j => (f j).separation
  obtain ⟨E,e,k⟩ := envelope (fun j => 4*(cost m p:ℤ)^3*C j) m
  refine ⟨E,e,?_⟩
  intro L x y i X Y u s b c tx ty
  by_contra z
  have r := l i (h.split u L x y) b c z
  have w := h.edge (L:=L) d u s
  rw [mul_assoc] at w
  have v := w.trans (mul_le_mul_of_nonneg_left r (by positivity))
  have m' : 4*((2:ℤ)^L)^(2*m+1) ≤ E*(sz X + sz Y)^2 := by
    refine (mul_le_mul_of_nonneg_left v (by decide : (0:ℤ)≤4)).trans ?_
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (k _ u) (sq_nonneg _)
  have j : (sz X + sz Y)^2 ≤ 2*(1+sz X)^2 + 2*(1+sz Y)^2 := by
    nlinarith only [sz_nonneg X,sz_nonneg Y,sq_nonneg (sz X - sz Y)]
  linarith only [tx,ty,m',mul_le_mul_of_nonneg_left j e.le]


theorem Twin.collision (h : Twin m f p) :
    ∃ E : ℤ, 0 < E ∧ ∀ {L : ℕ} {x y : Point} {i : ℕ} {X : Vec},
      i < m → x i = 0 → y i = L →
      Hit n (f i).points (modGrid m L p x x) X →
      Hit n (f i).points (modGrid m L p y y) X →
      ((2:ℤ)^L)^(2*m+1) ≤ E*(1+sz X)^2 := by
  choose C a l using fun j => (f j).size
  obtain ⟨E,e,k⟩ := envelope (fun j => (cost m p:ℤ)^4*C j) m
  refine ⟨E,e,?_⟩
  intro L x y i X u a b v w
  obtain ⟨d,t,r,j⟩ := h.away u a b
  have s := h.split u L y y
  have cp := s.dg.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr t)
  have dp := Nat.pos_of_dvd_of_pos t s.gp
  have cd : Cut (f i).D d d 1 := ⟨mul_one _,dp,Nat.one_pos,cp,0,by simp⟩
  have hd : d ∣ modGrid m L p y y := t.trans (s.eq ▸ dvd_mul_right ..)
  have z := l i (h.split u L x x) cd v (Hit.down (f i).row w (h.pos ..) hd) r
  have g : (2^L)^(2*m+1) ≤ cost m p^4 *
      (modGrid m L p x x * outer m L p i x x * (d*d)) := by
    rw [show 2*m+1=m+(m-1)+2 by omega,pow_add _ (m+(m-1))]
    exact (Nat.mul_le_mul (h.endpoint u L x) (Nat.pow_le_pow_left j 2)).trans_eq (by ring)
  have g' : ((2:ℤ)^L)^(2*m+1) ≤ (cost m p:ℤ)^4 *
      ((modGrid m L p x x:ℤ) * outer m L p i x x * ((d:ℤ)*d)) := by exact_mod_cast g
  refine (g'.trans (mul_le_mul_of_nonneg_left z (by positivity))).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (k _ u) (sq_nonneg _)

#print axioms Twin.unique
#print axioms Twin.collision

end
end ThreeCubesResearch.HA

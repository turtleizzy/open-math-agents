import Dec30HAGridScale
import Dec30HASeparation
import Dec30HANormHeight

/-! Distinct hits at an edge and coincident hits at opposite faces both force large height. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

variable {f : ℕ → Anchor n}

theorem envelope (A : ℕ → ℤ) (m : ℕ) : ∃ E : ℤ, 0 < E ∧ ∀ i < m,A i ≤ E := by
  refine ⟨1 + ∑ i ∈ range m,|A i|,by positivity,?_⟩
  intro i u
  apply (le_abs_self _).trans
  exact (single_le_sum (f:=fun j => |A j|) (fun j _ => abs_nonneg _) (mem_range.mpr u)).trans
    (le_add_of_nonneg_left (by decide))

theorem PoleGrid.unique (h : PoleGrid m f p) (d : 2 ≤ m) :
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

theorem PoleGrid.collision (h : PoleGrid m f p) (d : 2 ≤ m) :
    ∃ E : ℤ, 0 < E ∧ ∀ {L : ℕ} {x y : Point} {i : ℕ} {X : Vec},
      i < m → (modGrid m L p x x).Coprime (modGrid m L p y y) →
      Hit n (f i).points (modGrid m L p x x) X →
      Hit n (f i).points (modGrid m L p y y) X →
      ((2:ℤ)^L)^(2*m+1) ≤ E*(1+sz X)^2 := by
  choose C a l using fun j => (f j).size
  obtain ⟨E,e,k⟩ := envelope (fun j => (cost m p:ℤ)^4*C j) m
  refine ⟨E,e,?_⟩
  intro L x y i X u co b c
  have r := l i (h.split u L x x) (h.split u L y y) b c co
  have w := h.ends d u L x y
  refine (w.trans (mul_le_mul_of_nonneg_left r (by positivity))).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (k _ u) (sq_nonneg _)

#print axioms PoleGrid.unique
#print axioms PoleGrid.collision

end
end ThreeCubesResearch.HA

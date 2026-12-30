import Dec30HAGridCollision
import Dec30HACrossing

/-! The worst-case height exponent for these fixed anchor rows occurs on every sufficiently large multiplicative scale. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

variable {f : ℕ → Anchor n}

theorem PoleGrid.at_scale (h : PoleGrid m f p) (d : 2 ≤ m) :
    ∃ E : ℤ, 0 < E ∧ ∀ L : ℕ, ∃ q : ℕ,
      (2^L)^m ≤ cost m p*q ∧ q ≤ (2^L)^m ∧ ∀ i < m, ∀ X, Hit n (f i).points q X →
        ((2:ℤ)^L)^(2*m+1) ≤ E*(1+sz X)^2 := by
  obtain ⟨C,c,u⟩ := h.unique d
  obtain ⟨D,a,v⟩ := h.collision d
  refine ⟨C+D,add_pos c a,?_⟩
  intro L
  let P := fun X => (C+D)*(1+sz X)^2 < ((2:ℤ)^L)^(2*m+1)
  by_contra! bad
  have z (x : Point) (_ : Cell (L+1) m x) : ∃ i < m, ∃ X,
      P X ∧ Hit n (f i).points (modGrid m L p x x) X := by
    obtain ⟨i,r,X,l,t⟩ := bad _ (h.good.lower (identical x m)) (modGrid_upper ..)
    exact ⟨i,r,X,t,l⟩
  have w (X) (e : P X) : C*(1+sz X)^2 < ((2:ℤ)^L)^(2*m+1) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right a.le) (sq_nonneg _)) e
  obtain ⟨i,b,x,y,_,_,co,X,r,k,j⟩ := common (R:=fun i => (f i).points)
    (fun i _ => (f i).row) h.good L P z
    (fun _ _ s _ t _ _ e g k l => u t s k l (w _ e) (w _ g))
  exact r.not_ge ((v b co k j).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left c.le) (sq_nonneg _)))

theorem scale_for (d : 2 ≤ m) (p : 0 < q) :
    ∃ L : ℕ, q ≤ (2^L)^m ∧ (2^L)^m ≤ 2^m*q := by
  have e : ∃ L : ℕ, q ≤ (2^L)^m :=
    ⟨q,(Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by omega) _)⟩
  refine ⟨Nat.find e,Nat.find_spec e,?_⟩
  obtain zero | ⟨j,z⟩ := em (Nat.find e = 0) |>.imp_right Nat.exists_eq_succ_of_ne_zero
  · rw [zero,pow_zero,one_pow];exact Nat.mul_pos (Nat.two_pow_pos m) p
  have v := Nat.find_min e (show j < Nat.find e by omega)
  rw [z,pow_succ,mul_comm,mul_pow]
  exact Nat.mul_le_mul_left _ (by omega)


theorem PoleGrid.sharp (h : PoleGrid m f p) (d : 2 ≤ m) :
    ∃ E : ℤ, 0 < E ∧ ∃ R : ℕ, ∀ r : ℕ, R ≤ r → ∃ q : ℕ,
      r ≤ q ∧ q ≤ (2^m*cost m p)*r ∧ ∀ i < m, ∀ X, Hit n (f i).points q X →
        (q:ℤ)^(2*m+1) ≤ E*sz X^(2*m) := by
  obtain ⟨E,e,z⟩ := h.at_scale d
  refine ⟨(4*E)^m,by positivity,E.natAbs+1,?_⟩
  intro r hr
  have rp : 0 < r := by omega
  have w := h.good.cost_pos
  obtain ⟨L,l,j⟩ := scale_for d (Nat.mul_pos w rp)
  obtain ⟨q,u,v,s⟩ := z L
  have a := Nat.le_of_mul_le_mul_left (l.trans u) w
  refine ⟨q,a,v.trans (j.trans_eq (mul_assoc ..).symm),?_⟩
  intro i b X t
  have g := s i b X t
  have o : E < ((2:ℤ)^L)^(2*m+1) := by
    have i := a.trans (v.trans (Nat.pow_le_pow_right (Nat.two_pow_pos L)
      (show m ≤ 2*m+1 by omega)))
    have j : (r:ℤ) ≤ ((2:ℤ)^L)^(2*m+1) := by exact_mod_cast i
    omega
  have p : 0 < sz X := by
    by_contra! k
    rw [le_antisymm k (sz_nonneg X)] at g
    simp at g
    exact o.not_ge g
  have m' : ((2:ℤ)^L)^(2*m+1) ≤ 4*E*sz X^2 := by
    have i : (1+sz X)^2 ≤ 4*sz X^2 := by nlinarith
    exact g.trans ((mul_le_mul_of_nonneg_left i e.le).trans_eq (by ring))
  have x : (q:ℤ) ≤ ((2:ℤ)^L)^m := by exact_mod_cast v
  apply (pow_le_pow_left₀ (by positivity) x _).trans
  rw [←pow_mul,mul_comm m,pow_mul,pow_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) m' _

#print axioms PoleGrid.sharp
#print axioms PoleGrid.at_scale
#print axioms scale_for

end
end ThreeCubesResearch.HA

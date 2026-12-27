import Dec27TransferBasic

/-! A finite bound for a zero crossing of the coordinate sum. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

def step (t : ℕ → ℤ) (j : ℕ) := t (j+1)-t j

variable {R u a Q : ℤ} {K : ℕ}

theorem no_positive (hr : 0<R) (hu : 0<u) (ha : 0≤a) (hk : 2*R≤K*u)
    (t : ℕ → ℤ) (h0 : 0≤t 0) (big : ∀ j, j≤K+1 → a < |t j|)
    (small : ∀ j, j≤K → |step t j|≤a)
    (eq : ∀ j, j<K → R*(step t j-step t (j+1))=u*t (j+1)) : False := by
  have pos (j : ℕ) (hj : j≤K+1) : a<t j := by
    induction j with
    | zero => simpa [abs_of_nonneg h0] using big 0 hj
    | succ j ih =>
      have he := (abs_le.mp (small j (by omega))).1
      unfold step at he
      have hp := ih (by omega)
      simpa [abs_of_nonneg (show 0≤t (j+1) by omega)] using big _ hj
  have fall (j : ℕ) (hj : j≤K) :
      (j:ℤ)*u*(a+1)≤R*(step t 0-step t j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr (pos (j+1) (by omega))) hu.le
      push_cast
      linarith [ih (by omega),eq j (by omega)]
  have s0 := (abs_le.mp (small 0 (Nat.zero_le _))).2
  have sk := (abs_le.mp (small K le_rfl)).1
  have last := mul_le_mul_of_nonneg_left (show step t 0-step t K≤2*a by omega) hr.le
  have first := mul_le_mul_of_nonneg_right hk (show 0≤a+1 by omega)
  linarith [fall K le_rfl]

theorem crossing (hr : 0<R) (hu : 0<u) (hk : 2*R≤K*u)
    (t : ℕ → ℤ) (diff : ∀ j, j≤K → R*(step t j)^2≤Q)
    (eq : ∀ j, j<K → R*(step t j-step t (j+1))=u*t (j+1)) :
    ∃ j, j≤K+1 ∧ R*(t j)^2≤Q := by
  by_contra! hn
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (K+1)) (fun j => |step t j|)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hi
  let a := |step t i|
  have big (j : ℕ) (hj : j≤K+1) : a < |t j| :=
    sq_lt_sq.mp (lt_of_mul_lt_mul_left ((diff i (by omega)).trans_lt (hn j hj)) hr.le)
  have small (j : ℕ) (hj : j≤K) : |step t j|≤a :=
    hm j (Finset.mem_range.mpr (by omega))
  rcases le_total 0 (t 0) with h|h
  · exact no_positive hr hu (abs_nonneg _) hk t h big small eq
  refine no_positive hr hu (show 0≤a from abs_nonneg _) hk (fun j => -t j) (by simpa) ?_ ?_ ?_
  · intro j hj
    simpa using big j hj
  · intro j hj
    rw [show step (fun k => -t k) j= -step t j by unfold step;ring,abs_neg]
    exact small j hj
  · intro j hj
    have e := eq j hj
    unfold step at *
    linarith

#print axioms crossing

end ThreeCubesResearch.ResidualTransfer

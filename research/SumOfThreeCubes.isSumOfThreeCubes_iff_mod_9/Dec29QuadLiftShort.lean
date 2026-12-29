import Mathlib

/-! Two independent short directions for a square root of a fixed negative integer. -/
namespace ThreeCubesResearch.QuadLift

theorem short (B : ℕ) (pos : 0< B) (t : ℤ) :
    ∃ a b : ℤ, (a≠0 ∨ b≠0) ∧ |a|≤ B.sqrt ∧ |b|≤ B.sqrt ∧ (B:ℤ)∣b-t*a := by
  let _ : NeZero B := ⟨pos.ne'⟩
  let S := Fin (B.sqrt+1)
  let f (u : S × S) : ZMod B := ↑((u.2.val:ℤ)-t*u.1.val)
  have h : Fintype.card (ZMod B) < Fintype.card (S × S) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt B
  obtain ⟨⟨w,x⟩,⟨y,z⟩,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f h
  have g (v u : S) : |(v.val:ℤ)-u.val|≤ B.sqrt := by
    have vl := v.isLt
    have ul := u.isLt
    exact abs_le.mpr ⟨by omega,by omega⟩
  refine ⟨(y.val:ℤ)-w.val,(z.val:ℤ)-x.val,?_,g _ _,g _ _,?_⟩
  · by_contra! q
    exact ne (Prod.ext (Fin.ext (by dsimp;omega)) (Fin.ext (by dsimp;omega)))
  · have vv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ B).mp e
    dsimp only at vv
    rw [show (z.val:ℤ)-x.val-t*(y.val-(w.val:ℤ)) =
        ((z.val:ℤ)-t*y.val)-(x.val-t*w.val) by ring]
    exact vv

theorem nonsingular {δ a b : ℤ} (h : δ<0) (u : a≠0 ∨ b≠0) :
    a*(δ*a)-b*b≠0 := by
  rcases u with g|g
  · nlinarith [mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero g),sq_nonneg b]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg a),sq_pos_of_ne_zero g]

theorem rotate {δ a b B t : ℤ} (q : B∣t^2-δ) (r : B∣b-t*a) :
    B∣δ*a-t*b := by
  rw [show δ*a-t*b=(t^2-δ)*(-a)+(b-t*a)*(-t) by ring]
  exact dvd_add (dvd_mul_of_dvd_left q _) (dvd_mul_of_dvd_left r _)

#print axioms short
#print axioms nonsingular
#print axioms rotate

end ThreeCubesResearch.QuadLift

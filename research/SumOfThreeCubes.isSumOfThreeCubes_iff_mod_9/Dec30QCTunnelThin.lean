import Dec30QCTunnelRelation

/-! Two adjacent sufficiently short witnesses point along the same line. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

structure Thin (A : Vec) (F : ℕ → Vec) (C : ℤ) (Y : ℕ) (v : Pt) : Prop where
  mem : cell A F Y v
  nz : active v
  tiny : C*len v ≤ Y

theorem Thin.len_le (t : Thin A F C X u) (pc : 0 < C) : len u ≤ (X:ℤ) :=
  (le_mul_of_one_le_left (len_nn _) (show (1:ℤ) ≤ C by omega)).trans t.tiny

theorem Thin.cut (t : Thin A F C X u) (s : Span p q B X) (pc : 0 < C) :
    |C*u.1| ≤ (↑(p*q:ℕ):ℤ)*B ∧ |C*u.2| ≤ (↑(p*q:ℕ):ℤ)*B := by
  rw [abs_mul,abs_mul,abs_of_pos pc]
  have bound : C*len u ≤ (↑(p*q:ℕ):ℤ)*B := t.tiny.trans (by exact_mod_cast s.top)
  exact ⟨(mul_le_mul_of_nonneg_left (left _) pc.le).trans bound,
    (mul_le_mul_of_nonneg_left (right _) pc.le).trans bound⟩

theorem direction (f : Row n F) (pr : Primes p q) (pk : 0 < K) (pc : 0 < C)
    (rate : 2*K*(↑(p*q:ℕ):ℤ)^2 < C^2) (det : Restricted p q A F K)
    (sx : Span p q B X) (sy : Span p q B Y) (mx : Smooth p q X) (my : Smooth p q Y)
    (tx : Thin A F C X u) (ty : Thin A F C Y v) :
    area u v=0 := by
  have pb := sx.pos
  have d := det B sx.smooth u v
    (tx.mem.drop f pb (smooth_pos pr mx) sx.sub) (ty.mem.drop f pb (smooth_pos pr my) sy.sub)
  obtain ⟨a,b⟩ := tx.cut sx pc
  obtain ⟨c,e⟩ := ty.cut sy pc
  have k := Axes.small_det a b c e
  rw [show C*u.1*(C*v.2)-C*u.2*(C*v.1)=C^2*area u v by unfold area; ring,abs_mul,
    abs_of_nonneg (sq_nonneg _)] at k
  by_contra nz
  have lo := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero pk.ne' nz)) ((dvd_abs _ _).mpr d)
  rw [abs_mul,abs_of_pos pk] at lo
  have z := mul_lt_mul_of_pos_right rate (by positivity : 0 < (B:ℤ)^2)
  linarith [mul_le_mul_of_nonneg_left lo (sq_nonneg C),mul_le_mul_of_nonneg_left k pk.le]

#print axioms direction

end
end Tunnel

end ThreeCubesResearch.QC

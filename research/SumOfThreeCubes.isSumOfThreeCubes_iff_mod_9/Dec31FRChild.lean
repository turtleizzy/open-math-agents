import Dec31FRCross

/-! At each prime one additional patch identifies the squared coordinates
of the central direction at a precision exceeding the possible denominator. -/
namespace ThreeCubesResearch.FR

open Stride XS FX.Mesh
set_option maxHeartbeats 900000

variable {p q r M : ℕ} {n H k z : ℤ} {X Y U V W B C : Vec}

theorem high_cancel (hp : p.Prime) (lp : p ≤ M)
    (a : (high M p:ℤ)^2 ∣ k*z) (nz : k ≠ 0) (b : |k| ≤ (M:ℤ)^2) :
    (high M p:ℤ) ∣ z := by
  have s : |k| < (high M p:ℤ) := b.trans_lt (by exact_mod_cast (high_bounds hp lp).1)
  have h : |k| * (high M p:ℤ) < (high M p:ℤ)^2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_right s ((abs_nonneg _).trans_lt s)
  unfold high at a h ⊢
  rw [Nat.cast_pow,← pow_mul] at a h
  rw [Nat.cast_pow]
  exact Block.cancel hp a nz h

theorem shift_direction (e : cross B W = 0) (Y : Vec) (i : Fin 3) :
    B i * dot W Y = W i * dot B Y := by
  unfold dot
  linear_combination Y 0 * cross_coord e i 0 + Y 1 * cross_coord e i 1 +
    Y 2 * cross_coord e i 2

theorem Patch.observe (s : Patch n H q X U V) (t : Patch n H r Y B C)
    (nz : n ≠ 0) (hp : p.Prime) (lp : p ≤ M) (dr : q ∣ r)
    (m : (high M p)^2 ∣ r) (e : congr q Y X)
    (d : 324*|n| * H^3*r < (q:ℤ)^2) (h : 2*H^2 ≤ (M:ℤ)^2) :
    Sample (high M p) n (3*dot (cross U V) X) ((3*n) • cross U V) Y := by
  have a := Int.natCast_dvd_natCast.mpr m
  rw [Nat.cast_pow] at a
  have f := (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans a
  refine ⟨(f.trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))).trans t.base,?_⟩
  obtain ⟨g,j⟩ := s.move t nz dr e d
  obtain ⟨i,k⟩ := exists_coord t.span
  intro l
  simp only [Pi.smul_apply,smul_eq_mul,←g]
  apply high_cancel hp lp _ k ((coord _ i).trans (t.norm.trans h))
  apply a.trans
  convert dvd_mul_of_dvd_left (t.polarization.2 l) (cross U V i) using 1
  linear_combination (3*n)*cross_coord j i l - (3*Y l^2)*shift_direction j Y i

#print axioms Patch.observe

end ThreeCubesResearch.FR

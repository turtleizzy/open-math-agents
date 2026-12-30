import Dec30QCKitPoint

/-! A Richmond point tending to the direction (1,−1,0) modulo an arbitrarily large modulus. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

theorem rich (n c : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ (B : Vec) (U : ℤ), U ≠ 0 ∧ cube B = n*U^3*c ∧
      (B 0:ZMod m) = 1 ∧ (B 1:ZMod m) = -1 ∧ (B 2:ZMod m) = 0 ∧ (U:ZMod m) = 0 := by
  let K := 3*n*c*(m:ℤ)^3
  let H := 1-K+K^2
  have hp : 0 < H := by unfold H;nlinarith [sq_nonneg (2*K-1)]
  have ek : (K:ZMod m) = 0 := by simp [K]
  refine ⟨![1+K^3,3*K-1-K^3,3*K*(1-K)],3*(m:ℤ)*H,by positivity,?_,?_⟩
  · have e : cube ![1+K^3,3*K-1-K^3,3*K*(1-K)] = 9*K*H^3 := by
      simp [cube,H]
      ring
    rw [e,show K = 3*n*c*(m:ℤ)^3 by rfl]
    ring
  simp [ek]

theorem big_multiple (s : ℤ) (M : ℕ) (ns : s ≠ 0) (hm : 0 < M) (h : ℤ) :
    ∃ m : ℕ, h.natAbs < m ∧ s*M ∣ (m:ℤ) := by
  refine ⟨(h.natAbs+1)*(s.natAbs*M),?_,?_⟩
  · have p : 0 < s.natAbs := Int.natAbs_pos.mpr ns
    exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_mul_of_pos_right (h.natAbs+1) (by positivity))
  push_cast
  exact dvd_mul_of_dvd_right (mul_dvd_mul ((dvd_abs ..).mpr (dvd_refl _)) (dvd_refl _)) _

theorem rich_polar {m : ℕ} (A B : Vec)
    (be : (B 0:ZMod m) = 1) (bf : (B 1:ZMod m) = -1) (bg : (B 2:ZMod m) = 0) :
    (polar A B:ZMod m) = (A 0:ZMod m)+A 1 ∧
    (polar B A:ZMod m) = (A 0:ZMod m)^2-(A 1:ZMod m)^2 := by
  simp [polar,be,bf,bg,sub_eq_add_neg]

theorem special_root {n D c : ℤ} {A : Vec} {M : ℕ}
    (hn : n ≠ 0) (hm : 0 < M) (hd : D ≠ 0) (ha : A 2 ≠ 0)
    (hs : A 0+A 1 ≠ 0) :
    ∃ (B : Vec) (U : ℤ), U ≠ 0 ∧ cube B = n*U^3*c ∧
      (A 0+A 1)*M ∣ U ∧ (A 0+A 1)*M ∣ polar A B - (A 0+A 1) ∧
      (A 0+A 1) ∣ polar B A ∧ disc (raw A B n D (polar A B) (polar B A) U c) ≠ 0 := by
  obtain ⟨m,hi,d⟩ := big_multiple _ M hs hm (special n D A)
  obtain ⟨B,U,hU,hit,be,bf,bg,hu⟩ := rich n c m (by omega)
  obtain ⟨he,hc⟩ := rich_polar A B be bf bg
  have k : (A 0+A 1:ℤ) ≡ polar A B [ZMOD (m:ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_add,he]
  have l : (A 0)^2-(A 1)^2 ≡ polar B A [ZMOD (m:ℤ)] := by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_pow,Int.cast_pow,hc]
  refine ⟨B,U,hU,hit,dvd_trans d ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hu),
    dvd_trans d k.dvd,?_,?_⟩
  · have a := dvd_trans (dvd_mul_right _ _) (dvd_trans d l.dvd)
    exact (dvd_sub_left (show A 0 + A 1 ∣ A 0^2-A 1^2 from ⟨A 0-A 1,by ring⟩)).mp a
  intro z
  have p := disc_zero A B n D (polar A B) (polar B A) U c be bf bg he hc hu
  rw [z,Int.modEq_iff_dvd,sub_zero,Int.natCast_dvd] at p
  exact hi.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (by unfold special;positivity)) p)

#print axioms special_root

end Kit

end ThreeCubesResearch.QC

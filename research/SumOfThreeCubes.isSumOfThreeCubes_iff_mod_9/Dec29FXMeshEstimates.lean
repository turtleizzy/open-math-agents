import Dec29FXMeshSwitch

/-! Integer inequalities for local steps in the two-prime-factor switch. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS MeshContact

def Sized (T : ℕ → Vec) (C : ℤ) (J : ℕ) : Prop :=
  ∀ q : ℕ, J ≤ q → ∀ i, (C * |T q i|)^3 ≤ (q : ℤ)^4

def Short (B H : ℕ) (n : ℤ) (v : Vec) : Prop :=
  ∀ i, 16 * |n|^2 * |v i|^2 ≤ (B : ℤ) * H

variable {q q' Q J B H M L m : ℕ} {C n r : ℤ} {T : ℕ → Vec}
  {X Y v w : Vec} {i j : Fin 3}

theorem abs_one (h : n ≠ 0) : 1 ≤ |n| :=
  Int.add_one_le_of_lt (abs_pos.mpr h)

theorem factor_lower (hn : n ≠ 0) (hm : 0 < M) :
    1 ≤ factor n M := by
  unfold factor
  exact Int.add_one_le_of_lt (mul_pos (mul_pos (by decide) (abs_pos.mpr hn)) (by positivity))

theorem cube_step (pos : 0 ≤ C)
    (h : (C * |X i|)^3 ≤ (Q : ℤ)^4)
    (h' : (C * |Y i|)^3 ≤ (Q : ℤ)^4)
    (step : Y = X + (m : ℤ) • v) :
    ((m : ℤ) * (C * |v i|))^3 ≤ 8 * (Q : ℤ)^4 := by
  let z := max |X i| |Y i|
  have z0 : 0 ≤ z := (abs_nonneg _).trans (le_max_left _ _)
  have bz : (C * z)^3 ≤ (Q : ℤ)^4 := by
    rcases le_total |X i| |Y i| with hh | hh
    · simpa only [z,max_eq_right hh] using h'
    · simpa only [z,max_eq_left hh] using h
  have a : (m : ℤ) * |v i| ≤ 2 * z := by
    rw [two_mul]
    calc
      _ = |Y i-X i| := by simp [step,abs_mul]
      _ ≤ |Y i|+|X i| := abs_sub _ _
      _ ≤ z+z := add_le_add (le_max_right ..) (le_max_left ..)
  calc
    _ ≤ (C * (2 * z))^3 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left a pos
    _ = 8 * (C*z)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bz (by decide)

theorem step_upper (size : Sized T C J) (cp : 0 < C)
    (hq : J ≤ q) (qp : 0 < q) (u : q ≤ q') (d : q' ≤ M*q)
    (step : T q' = T q + (q : ℤ) • v) (i : Fin 3) :
    (C * |v i|)^3 ≤ 8 * (M : ℤ)^4 * q := by
  have a := (size q hq i).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (u.trans d)) 4)
  have b := (size q' (hq.trans u) i).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr d) 4)
  have h := cube_step cp.le a b step
  rw [mul_pow,Nat.cast_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (q : ℤ)^3 by positivity)
  exact h.trans_eq (by ring)

theorem step_strip (hn : n ≠ 0) (pm : 0 < M)
    (size : Sized T (factor n M) J) (u : Band (B*H^3) M L)
    (large : J ≤ B) (pb : 0 < B) (ph : 0 < H) (pm' : 0 < m) (sm : m ≤ M)
    (step : T (B*(m*L)) = T (B*L) + ((B*L : ℕ) : ℤ) • v) :
    Short B H n v := by
  have lp := u.pos (Nat.mul_pos pb (pow_pos ph _))
  have qb := Nat.le_mul_of_pos_right B lp
  have h1 : B * L ≤ B * (m*L) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pm')
  have h2 : B * (m*L) ≤ M * (B*L) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_right _ sm
  have lower : 8 * |n| * (M : ℤ)^2 ≤ factor n M := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (show 1 ≤ (M : ℤ) by exact_mod_cast pm) (by decide : 2 ≤ 12)) (by positivity)
  intro i
  have t := step_upper size (show 0 < factor n M from factor_lower hn pm)
    (large.trans qb) (pb.trans_le qb) h1 h2 step i
  have h3 : (8 * |n| * (M : ℤ)^2 * |v i|)^3 ≤ 8 * (M : ℤ)^4 * (B*L : ℕ) :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right lower (abs_nonneg _)) 3).trans t
  rw [Nat.cast_mul] at h3
  have h4 : (L : ℤ)^2 ≤ (M : ℤ)^4 * ((B : ℤ)*H^3) := by exact_mod_cast u.2
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (show (0 : ℤ)<64*M^12 by positivity)
  calc
    _ = ((8 * |n| * (M : ℤ)^2 * |v i|)^3)^2 := by ring
    _ ≤ (8 * (M : ℤ)^4 * (B*L))^2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = 64 * (M : ℤ)^8 * B^2 * L^2 := by ring
    _ ≤ 64 * (M : ℤ)^8 * B^2 * ((M : ℤ)^4 * ((B : ℤ)*H^3)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem strip_height (hn : n ≠ 0) (pm : 0 < M)
    (size : Sized T (factor n M) J) (u : Band (B*H^3) M L)
    (large : J ≤ B) (pb : 0 < B) (ph : 0 < H) (i : Fin 3) :
    |T (B*L) i| ≤ (B : ℤ)^2 * M^3 * H^2 := by
  have lp := u.pos (Nat.mul_pos pb (pow_pos ph _))
  have t := size (B*L) (large.trans (Nat.le_mul_of_pos_right B lp)) i
  have h : (L : ℤ)^2 ≤ (M : ℤ)^4 * ((B : ℤ)*H^3) := by exact_mod_cast u.2
  rw [Nat.cast_mul] at t
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (factor n M * |T (B*L) i|)^3 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _)
        (factor_lower hn pm)) _
    _ ≤ ((B : ℤ)*L)^4 := t
    _ = (B : ℤ)^4 * (L^2)^2 := by ring
    _ ≤ (B : ℤ)^4 * ((M : ℤ)^4 * ((B : ℤ)*H^3))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = (B : ℤ)^6 * H^6 * M^8 := by ring
    _ ≤ (B : ℤ)^6 * H^6 * M^9 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show 1 ≤ (M : ℤ) by exact_mod_cast pm) (by decide)) (by positivity)
    _ = _ := by ring

theorem short_pair (hn : n ≠ 0) (pb : 0 < B) (ph : 0 < H)
    (small : 16 * |n|^2 * r^2 ≤ (B : ℤ)*H) :
    6 * |n| * r^2 < (B : ℤ)*H := by
  have one := abs_one hn
  have lt : 6*|n| < 16*|n|^2 := by nlinarith
  by_cases nz : r = 0
  · rw [nz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    positivity
  exact (mul_lt_mul_of_pos_right lt (sq_pos_of_ne_zero nz)).trans_le small

theorem short_unit (hn : n ≠ 0) (small : 16 * |n|^2 * r^2 ≤ (B : ℤ)*H) :
    16 * r^2 ≤ (B : ℤ)*H := by
  have a := one_le_pow₀ (abs_one hn) (n := 2)
  apply le_trans _ small
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by decide) a) (sq_nonneg _)

theorem short_linear (hn : n ≠ 0) (small : 16 * |n|^2 * r^2 ≤ (B : ℤ)*H) :
    r ≤ (B : ℤ)*H := by
  have := short_unit hn small
  nlinarith

theorem short_dot (hn : n ≠ 0) (pb : 0 < B) (ph : 0 < H)
    (small : 16 * |n|^2 * r^2 ≤ (B : ℤ)*H) (u : Band (B*H^3) M L) :
    3 * r * H < (L : ℤ) := by
  have pos : 0 < (B : ℤ)*H := by positivity
  have s : 9 * r^2 < (B : ℤ)*H := by nlinarith [short_unit hn small]
  have t : (B : ℤ)*H^3 ≤ (L : ℤ)^2 := by exact_mod_cast u.1
  have lt : (3*r*(H : ℤ))^2 < (L : ℤ)^2 := by
    apply lt_of_lt_of_le _ t
    convert mul_lt_mul_of_pos_right s (show 0 < (H : ℤ)^2 by positivity) using 1 <;> ring
  nlinarith [Nat.cast_nonneg (α := ℤ) L]

theorem short_line (hn : n ≠ 0) (pb : 0 < B)
    (small : 16 * |n|^2 * r^2 ≤ (B : ℤ)*H)
    (huge : (H : ℤ)*C^2 < B) : 3*r*|C| < (B : ℤ) := by
  have s := short_unit hn small
  have lt : (3*r*|C|)^2 < (B : ℤ)^2 := by
    rw [mul_pow,sq_abs]
    calc
      _ ≤ ((B : ℤ)*H) * C^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (B : ℤ)*(H*C^2) := by ring
      _ < (B : ℤ)*B := mul_lt_mul_of_pos_left huge (by positivity)
      _ = _ := by ring
  nlinarith [Nat.cast_nonneg (α := ℤ) B]

#print axioms step_strip
#print axioms strip_height
#print axioms short_dot
#print axioms short_line

end ThreeCubesResearch.MeshSharp

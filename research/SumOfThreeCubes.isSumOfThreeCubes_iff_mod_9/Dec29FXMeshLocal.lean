import Dec29FXMeshWeights

/-! Small diameters in the simplex give zero determinants of the
integer differences after division by their common modulus. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS MeshContact MeshIncidence Finset

variable {S : Finset ℕ} {n m' : ℤ} {M q r m t J : ℕ}
  {T : ℕ → Vec} {X v w u : Vec} {i : Fin 3}

theorem level_large (h : 2 ≤ t) : 2 ≤ t^234 :=
  h.trans (Nat.le_self_pow (by decide) _)

theorem core_large (h : 2 ≤ t) (tm : M^8 ≤ t) (good : t^234 ≤ m*M^8) :
    t^233 ≤ m := by
  apply le_of_mul_le_mul_right _ (show 0 < t by omega)
  rw [← pow_succ]
  exact good.trans (Nat.mul_le_mul_left _ tm)

theorem level_upper (size : Sized T (factor n M) J)
    (jq : J ≤ q) (qt : q ≤ t^234) (i : Fin 3) :
    (factor n M * |T q i|)^3 ≤ ((t^234:ℕ):ℤ)^4 :=
  (size q jq i).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr qt) _)

theorem core_upper (size : Sized T (factor n M) J)
    (hn : n ≠ 0) (pm : 0 < M) (jq : J ≤ q) (qt : q ≤ t^234) (i : Fin 3) :
    |T q i| ≤ (t:ℤ)^312 := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ ≤ (factor n M * |T q i|)^3 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _)
        (factor_lower hn pm)) _
    _ ≤ ((t^234:ℕ):ℤ)^4 := level_upper size jq qt i
    _ = _ := by rw [Nat.cast_pow,← pow_mul,← pow_mul]

theorem core_step (size : Sized T (factor n M) J)
    (hn : n ≠ 0) (pm : 0 < M) (mp : 0 < m)
    (good : t^234 ≤ m*M^8) (jq : J ≤ q) (qt : q ≤ t^234)
    (jr : J ≤ r) (rt : r ≤ t^234)
    (eq : T r = T q + (m:ℤ) • v) (i : Fin 3) :
    4*(M:ℤ)^4 * |v i| ≤ (t:ℤ)^78 := by
  have a := cube_step (show 0 ≤ factor n M from (by decide : (0:ℤ) ≤ 1).trans
    (factor_lower hn pm)) (level_upper size jq qt i) (level_upper size jr rt i) eq
  have b : (m:ℤ) * (factor n M * |v i|) ≤ 2*((t:ℤ)^234 * (t:ℤ)^78) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    apply a.trans
    rw [Nat.cast_pow,mul_pow,← pow_add,← pow_mul,← pow_mul]
    norm_num
  have c : (t:ℤ)^234 ≤ (m:ℤ)*M^8 := by exact_mod_cast good
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2 * (m*M^8) by positivity)
  calc
    _ = (m:ℤ) * (8*M^12 * |v i|) := by ring
    _ ≤ (m:ℤ) * (factor n M * |v i|) := by
      have lb : 8*(M:ℤ)^12 ≤ factor n M :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by decide) (abs_one hn))
          (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lb (abs_nonneg _))
        (Nat.cast_nonneg _)
    _ ≤ 2*((t:ℤ)^234 * (t:ℤ)^78) := b
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c (by positivity))
        (by decide)

theorem width_of_step (pm : 0 < M)
    (b : 4*(M:ℤ)^4 * |v i| ≤ (t:ℤ)^78) : |v i| ≤ (t:ℤ)^78 :=
  (le_mul_of_one_le_left (abs_nonneg _)
    (show 1 ≤ 4*(M:ℤ)^4 from (show (0:ℤ) < 4*M^4 by positivity))).trans b

theorem det_divisible (cop : IsCoprime m' n) (h : m' ∣ cube X - n)
    (a : m' ∣ polar v X) (b : m' ∣ polar w X) (c : m' ∣ polar u X) :
    m' ∣ det v w u := by
  have z : m' ∣ det v w u * cube X := by
    rw [show det v w u * cube X = det X w u * polar v X +
      det v X u * polar w X + det v w X * polar u X by
        simp [det,dot,cross,cube,polar]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _))
      (dvd_mul_of_dvd_right c _)
  apply cop.dvd_of_dvd_mul_right
  simpa only [mul_sub,sub_sub_cancel] using dvd_sub z (dvd_mul_of_dvd_right h (det v w u))

def Slender (M t : ℕ) (v : Vec) : Prop :=
  ∀ i, 4*(M:ℤ)^4 * |v i| ≤ (t:ℤ)^78

theorem Slender.scaled (b : Slender M t v) (i : Fin 3) :
    |((4*(M:ℤ)^4) • v) i| ≤ (t:ℤ)^78 := by
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity)]
  exact b i

theorem det_shrunk (pm : 0 < M) (mp : 0 < m) (good : t^234 ≤ m*M^8)
    (a : Slender M t v) (b : Slender M t w) (c : Slender M t u)
    (d : (m:ℤ) ∣ det v w u) : det v w u = 0 := by
  let e := 4*(M:ℤ)^4
  have h := dot_bound (cross_bound a.scaled b.scaled) c.scaled
  change |det (e • v) (e • w) (e • u)| ≤ _ at h
  rw [show det (e • v) (e • w) (e • u) = e^3 * det v w u by
    simp [det,dot,cross]; ring,abs_mul,abs_of_nonneg (by unfold e; positivity : 0 ≤ e^3)]
    at h
  apply zero_of_small_dvd d
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ e^3 by unfold e; positivity)
  calc
    _ ≤ 3*(2*((t:ℤ)^78)^2)*(t:ℤ)^78 := h
    _ = 6*(t:ℤ)^234 := by
      rw [←mul_assoc,mul_assoc,←pow_mul,←pow_add]
      norm_num
    _ ≤ 6*((m:ℤ)*M^8) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast good) (by decide)
    _ ≤ 6*((m:ℤ)*M^12) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (show (1:ℤ) ≤ M by exact_mod_cast pm) (by decide))
        (by positivity)) (by decide)
    _ < 64*((m:ℤ)*M^12) := mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by unfold e; ring

#print axioms core_step
#print axioms det_divisible
#print axioms det_shrunk

end ThreeCubesResearch.MeshSharp

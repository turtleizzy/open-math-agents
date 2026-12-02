import SquarefreeCubicSpacing

/-! Finite counts on a prescribed residue class of primitive binary-cubic parameters. -/
namespace ThreeCubesResearch.SquarefreeCubicGrid

open Finset SquarefreeCubicSpacing

def grid (Y : ℕ) : Finset (ℕ × ℕ) := range Y ×ˢ range Y

def coord (M A Y i : ℕ) : ℕ := A + M * (Y + i)

def point (M A B Y : ℕ) (ij : ℕ × ℕ) : ℕ × ℕ :=
  (coord M A Y ij.1, coord M B Y ij.2)

def rectGrid (U V : ℕ) : Finset (ℕ × ℕ) := range U ×ˢ range V

def rectPoint (M A B U V : ℕ) (ij : ℕ × ℕ) : ℕ × ℕ :=
  (coord M A U ij.1, coord M B V ij.2)

theorem rect_injective {M : ℕ} (hM : 0 < M) (A B U V : ℕ) :
    Function.Injective (rectPoint M A B U V) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  simp only [coord, Nat.add_left_cancel_iff, Nat.mul_right_inj hM.ne'] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem rect_mem_box {M A B U V : ℕ} (ha : A < M) (hb : B < M)
    {ij : ℕ × ℕ} (h : ij ∈ rectGrid U V) : rectPoint M A B U V ij ∈ rectangle (M * U) (M * V) := by
  have one {i C Y : ℕ} (hi : i ∈ range Y) (hC : C < M) :
      coord M C Y i ∈ Ico (M * Y) (2 * (M * Y)) := by
    have aux := Nat.mul_le_mul_left M (Nat.succ_le_of_lt (mem_range.mp hi))
    simp only [coord, mem_Ico, Nat.mul_add, Nat.mul_succ] at *
    omega
  exact mem_product.mpr ⟨one (mem_product.mp h).1 ha, one (mem_product.mp h).2 hb⟩

theorem point_injective {M : ℕ} (hM : 0 < M) (A B Y : ℕ) :
    Function.Injective (point M A B Y) := rect_injective hM A B Y Y

theorem point_mem_box {M A B Y : ℕ} (ha : A < M) (hb : B < M)
    {ij : ℕ × ℕ} (h : ij ∈ grid Y) : point M A B Y ij ∈ box (M * Y) := rect_mem_box ha hb h

private theorem div_index {i Y m : ℕ} (hi : i < Y) (hm : 0 < m) (hdiv : m ∣ Y) :
    i / m < Y / m := by
  apply (Nat.div_lt_iff_lt_mul hm).mpr
  rwa [Nat.div_mul_cancel hdiv]

private theorem coord_recover {M A Y i j m : ℕ} (hm : IsUnit (M : ZMod m))
    (hq : i / m = j / m) (hc : (coord M A Y i : ZMod m) = coord M A Y j) : i = j := by
  have he : (i : ZMod m) = j := by
    push_cast [coord] at hc
    exact add_left_cancel (hm.mul_left_cancel (add_left_cancel hc))
  have mod := (ZMod.natCast_eq_natCast_iff ..).mp he
  change i % m = j % m at mod
  have h₁ := Nat.div_add_mod i m
  have h₂ := Nat.div_add_mod j m
  rw [hq, mod] at h₁
  omega

theorem rect_root_small (M A B U V m : ℕ) (hm : 0 < m) (hdiv : m ∣ U)
    (hM : IsUnit (M : ZMod m)) (r : ZMod m) :
    ((rectGrid U V).filter fun ij =>
      (coord M A U ij.1 : ZMod m) = r * coord M B V ij.2).card ≤ (U * V) / m := by
  classical
  let s := (range (U / m)) ×ˢ (range V)
  calc
    _ ≤ s.card := by
      apply card_le_card_of_injOn (fun ij : ℕ × ℕ => (ij.1 / m, ij.2))
      · rintro ⟨i, j⟩ h
        obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp h).1
        exact mem_product.mpr ⟨mem_range.mpr (div_index (mem_range.mp hi) hm hdiv), hj⟩
      · rintro ⟨i, j⟩ hi ⟨k, l⟩ hk he
        obtain ⟨hi', rfl⟩ := Prod.mk.inj he
        exact Prod.ext (coord_recover hM hi' ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)) rfl
    _ = (U / m) * V := by simp [s]
    _ ≤ _ := by
      apply (Nat.le_div_iff_mul_le hm).mpr
      calc
        _ = (U / m * m) * V := by ring
        _ ≤ (U * V) := by rw [Nat.div_mul_cancel hdiv]

theorem count_root_small (M A B Y m : ℕ) (hm : 0 < m) (hdiv : m ∣ Y)
    (hM : IsUnit (M : ZMod m)) (r : ZMod m) :
    ((grid Y).filter fun ij =>
      (coord M A Y ij.1 : ZMod m) = r * coord M B Y ij.2).card ≤ Y ^ 2 / m := by
  simpa only [rectGrid,grid,pow_two] using rect_root_small M A B Y Y m hm hdiv hM r

theorem rect_common_small (M A B U V p : ℕ) (hp : 0 < p) (hu : p ∣ U) (hv : p ∣ V)
    (hM : IsUnit (M : ZMod p)) :
    ((rectGrid U V).filter fun ij => p ∣ coord M A U ij.1 ∧ p ∣ coord M B V ij.2).card ≤
      U * V / p ^ 2 := by
  classical
  let s := range (U / p) ×ˢ range (V / p)
  calc
    _ ≤ s.card := by
      apply card_le_card_of_injOn (fun ij : ℕ × ℕ => (ij.1 / p, ij.2 / p))
      · rintro ⟨i, j⟩ h
        obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp h).1
        exact mem_product.mpr ⟨mem_range.mpr (div_index (mem_range.mp hi) hp hu),
          mem_range.mpr (div_index (mem_range.mp hj) hp hv)⟩
      · rintro ⟨i, j⟩ hi ⟨k, l⟩ hk he
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        obtain ⟨_, di, dj⟩ := mem_filter.mp hi
        obtain ⟨_, dk, dl⟩ := mem_filter.mp hk
        have z {v : ℕ} (h : p ∣ v) : (v : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff v p).mpr h
        exact Prod.ext (coord_recover hM h₁ ((z di).trans (z dk).symm))
          (coord_recover hM h₂ ((z dj).trans (z dl).symm))
    _ = (U / p) * (V / p) := by simp [s]
    _ ≤ _ := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc
        _ = (U / p * p) * (V / p * p) := by ring
        _ ≤ U * V := by simp only [Nat.div_mul_cancel hu,Nat.div_mul_cancel hv,le_refl]

theorem count_common_small (M A B Y p : ℕ) (hp : 0 < p) (hdiv : p ∣ Y)
    (hM : IsUnit (M : ZMod p)) :
    ((grid Y).filter fun ij => p ∣ coord M A Y ij.1 ∧ p ∣ coord M B Y ij.2).card ≤
      Y ^ 2 / p ^ 2 := by
  simpa only [rectGrid,grid,pow_two] using rect_common_small M A B Y Y p hp hdiv hdiv hM

theorem rect_common_large (X Y p : ℕ) (hX : 0 < X) (hY : 0 < Y) (hp : 0 < p) :
    ((rectangle X Y).filter fun ij => p ∣ ij.1 ∧ p ∣ ij.2).card ≤ 4 * X * Y / p ^ 2 := by
  classical
  let s := range (2 * X / p) ×ˢ range (2 * Y / p)
  have idx {i X : ℕ} (hX : 0 < X) (hi : i ∈ Ico X (2 * X)) (di : p ∣ i) :
      0 < i / p ∧ i / p - 1 ∈ range (2 * X / p) := by
    have ip := hX.trans_le (mem_Ico.mp hi).1
    have back := Nat.div_mul_cancel di
    have pos : 0 < i / p := by by_contra! e; rw [Nat.eq_zero_of_le_zero e] at back; simp_all
    have le := Nat.div_le_div_right (c := p) (mem_Ico.mp hi).2.le
    exact ⟨pos, mem_range.mpr (by omega)⟩
  calc
    _ ≤ s.card := by
      apply card_le_card_of_injOn (fun ij : ℕ × ℕ => (ij.1 / p - 1, ij.2 / p - 1))
      · rintro ⟨i, j⟩ h
        obtain ⟨hb, di, dj⟩ := mem_filter.mp h
        exact mem_product.mpr ⟨(idx hX (mem_product.mp hb).1 di).2, (idx hY (mem_product.mp hb).2 dj).2⟩
      · rintro ⟨i, j⟩ hi ⟨k, l⟩ hk he
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
        obtain ⟨hij, di, dj⟩ := mem_filter.mp hi
        obtain ⟨hkl, dk, dl⟩ := mem_filter.mp hk
        have one {a b : ℕ} (ha : 0 < a / p) (hb : 0 < b / p) (da : p ∣ a)
            (db : p ∣ b) (e : a / p - 1 = b / p - 1) : a = b := by
          have q : a / p = b / p := by omega
          exact (Nat.div_mul_cancel da).symm.trans ((congrArg (· * p) q).trans (Nat.div_mul_cancel db))
        exact Prod.ext (one (idx hX (mem_product.mp hij).1 di).1 (idx hX (mem_product.mp hkl).1 dk).1 di dk h₁)
          (one (idx hY (mem_product.mp hij).2 dj).1 (idx hY (mem_product.mp hkl).2 dl).1 dj dl h₂)
    _ = (2 * X / p) * (2 * Y / p) := by simp [s]
    _ ≤ _ := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc
        _ = (2 * X / p * p) * (2 * Y / p * p) := by ring
        _ ≤ (2 * X) * (2 * Y) := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ = _ := by ring

theorem count_common_large (X p : ℕ) (hX : 0 < X) (hp : 0 < p) :
    ((box X).filter fun ij => p ∣ ij.1 ∧ p ∣ ij.2).card ≤ 4 * X ^ 2 / p ^ 2 := by
  simpa only [box,rectangle,pow_two,Nat.mul_assoc] using rect_common_large X X p hX hX hp

#print axioms point_mem_box
#print axioms count_root_small
#print axioms count_common_small
#print axioms count_common_large

end ThreeCubesResearch.SquarefreeCubicGrid

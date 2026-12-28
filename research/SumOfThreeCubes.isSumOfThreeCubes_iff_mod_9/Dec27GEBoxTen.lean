import Dec27GENormTen
import Dec27GEDuo

/-! The cubic on the ratio-nine plane at level ten has no integral point.
A direct representation of ten in the unrestricted problem is (1,1,2). -/

namespace ThreeCubesResearch.Dec27GE.Ten

theorem aux (t x y z : ℝ) (hN : N x y z = 10) (ht : T t = 0)
    (hw : 27 ≤ W t) :
    0 < A t x y z ∧
      (1/200 ≤ A t x y z → |B t x y z| ≤ 90 ∧ |D t y z| ≤ 18) := by
  have he := norm_identity t x y z ht
  rw [hN] at he
  have hq : (B t x y z)^2 + 27*(D t y z)^2 ≤
      (B t x y z)^2 + W t*(D t y z)^2 :=
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  have hq₀ : 0 ≤ (B t x y z)^2 + W t*(D t y z)^2 :=
    le_trans (by nlinarith [sq_nonneg (B t x y z),sq_nonneg (D t y z)]) hq
  constructor
  · by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hq₀]
  intro ha
  have hq₁ := mul_le_mul_of_nonneg_right ha hq₀
  have hq₂ : (B t x y z)^2 + 27*(D t y z)^2 ≤ 8000 := by linarith
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (D t y z)]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (B t x y z)]

theorem zbound (t x y z : ℝ) (hl : -46/5 ≤ t) (hh : t ≤ -9)
    (ha : 1/200 ≤ A t x y z) (ha' : A t x y z < 50)
    (hb : |B t x y z| ≤ 90) (hd : |D t y z| ≤ 18) : |z| < 2 := by
  have hd' : |t * D t y z| ≤ 46/5 * 18 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) hd (abs_nonneg _) (by norm_num)
  have he : 2*A t x y z - B t x y z - 3*(t*D t y z) = (6*t^2-108)*z := by
    unfold A B D
    ring
  have hc : 378 ≤ 6*t^2-108 := by nlinarith
  rw [abs_le] at hb hd'
  rw [abs_lt]
  constructor <;> by_contra! h <;> nlinarith

theorem ybound (t y z : ℝ) (hl : -46/5 ≤ t) (hh : t ≤ -9)
    (hd : |D t y z| ≤ 18) (hz : |z| ≤ 1) : |y| < 28 := by
  have hz' : |t*z| ≤ 46/5 * 1 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) hz (abs_nonneg _) (by norm_num)
  unfold D at hd
  rw [abs_le] at hd hz'
  rw [abs_lt]
  constructor <;> linarith

theorem xbound (t x y z : ℝ) (hl : -46/5 ≤ t) (hh : t ≤ -9)
    (ha : 1/200 ≤ A t x y z) (ha' : A t x y z < 50)
    (hy : |y| ≤ 27) (hz : |z| ≤ 1) :
    -10 < x-9*y+81*z ∧ x-9*y+81*z < 60 := by
  have hy' : |(t+9)*y| ≤ 1/5 * 27 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) hy (abs_nonneg _) (by norm_num)
  have hz' : |(t^2-81)*z| ≤ 4 * 1 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) hz (abs_nonneg _) (by norm_num)
  unfold A at ha ha'
  rw [abs_le] at hy' hz'
  constructor <;> linarith

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem residue : ∀ i : Fin 71, let w := (i.val:ℤ)-10
    27 ∣ 10-w^3 → w%9 = 4 := by decide +kernel

theorem restrict (x y z : ℤ) (hN : N x y z = 10)
    (hw : -10 < x-9*y+81*z ∧ x-9*y+81*z < 60) :
    (x-9*y+81*z)%9 = 4 := by
  let w := x-9*y+81*z
  have hc : 27 ∣ 10-w^3 := by
    refine ⟨x^2*y-5*x^2*z-11*x*y^2+192*x*y*z-621*x*z^2+17*y^3-729*y^2*z+
              7101*y*z^2-16983*z^3, ?_⟩
    rw [← hN]
    unfold N w
    ring
  let i : Fin 71 := ⟨(w+10).toNat, by unfold w; omega⟩
  have eq : (i.val:ℤ)-10=w := by simp only [i]; unfold w; omega
  have h := residue i
  dsimp only at h
  rw [eq] at h
  exact h hc

private def check (a b c : ℤ) := N (9*a-5+9*b-81*c) b c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem finite : ∀ a : Fin 8, ∀ b : Fin 55, ∀ c : Fin 3,
    check (a.val:ℤ) ((b.val:ℤ)-27) ((c.val:ℤ)-1) ≠ 10 := by
  decide +kernel

theorem exclude (x y z : ℤ) (hz : |z|<2) (hy : |y|<28)
    (hw : -10 < x-9*y+81*z ∧ x-9*y+81*z < 60) : N x y z ≠ 10 := by
  intro hN
  have hc := restrict x y z hN hw
  rw [abs_lt] at hz hy
  let a : Fin 8 := ⟨((x-9*y+81*z+5)/9).toNat, by omega⟩
  let b : Fin 55 := ⟨(y+27).toNat, by omega⟩
  let c : Fin 3 := ⟨(z+1).toNat, by omega⟩
  have e₁ : (b.val:ℤ)-27 = y := by simp only [b]; omega
  have e₂ : (c.val:ℤ)-1 = z := by simp only [c]; omega
  have e₃ : 9*(a.val:ℤ)-5+9*y-81*z=x := by simp only [a]; omega
  apply finite a b c
  unfold check
  rw [e₁,e₂,e₃]
  exact hN

theorem cast_norm {x y z : ℤ} (hN : N x y z = 10) :
    N (x:ℝ) (y:ℝ) (z:ℝ) = 10 := by
  unfold N at *
  exact_mod_cast hN

theorem norm_ten (x y z : ℤ) : N x y z ≠ 10 := by
  intro hN
  obtain ⟨t,hl,hh,ht⟩ := real_root
  obtain ⟨hu,hu',hw⟩ := bounds t hl hh
  have hv : Value t (A t x y z) := ⟨x,y,z,hN,rfl⟩
  have hp := (aux t x y z (cast_norm hN) ht hw).1
  obtain ⟨a,b,c,hM,hlo,hhi⟩ := balance ht hu hu' hp hv
  obtain ⟨hb,hd⟩ := (aux t a b c (cast_norm hM) ht hw).2 hlo
  have hc : |c| < 2 := by exact_mod_cast zbound t a b c hl hh hlo hhi hb hd
  have hc' : |(c:ℝ)| ≤ 1 := by
    exact_mod_cast (show |c| ≤ 1 by omega)
  have hb' : |b| < 28 := by exact_mod_cast ybound t b c hl hh hd hc'
  have hb'' : |(b:ℝ)| ≤ 27 := by
    exact_mod_cast (show |b| ≤ 27 by omega)
  have ha : -10 < a-9*b+81*c ∧ a-9*b+81*c < 60 := by
    exact_mod_cast xbound t a b c hl hh hlo hhi hb'' hc'
  exact exclude a b c hc hb' ha hM

theorem no_plane (s u : ℤ) : Pair.f 9 s u ≠ 10 := by
  rw [show Pair.f 9 s u = N s (-u) 0 by unfold Pair.f N; ring]
  exact norm_ten _ _ _

theorem no_triple (x y z : ℤ) (h : x+z = 9*(y+z)) :
    x^3+y^3+z^3 ≠ 10 := by
  rw [← Pair.back x y z 9 h]
  exact no_plane _ _

theorem no_normalized (v u : ℤ) : 100*v^3-54*v*u^2+27*u^3 ≠ 1 := by
  intro h
  apply no_plane (10*v) u
  unfold Pair.f
  linear_combination 10*h

#print axioms aux
#print axioms zbound
#print axioms ybound
#print axioms xbound
#print axioms restrict
#print axioms exclude
#print axioms norm_ten
#print axioms no_plane
#print axioms no_triple
#print axioms no_normalized

end ThreeCubesResearch.Dec27GE.Ten

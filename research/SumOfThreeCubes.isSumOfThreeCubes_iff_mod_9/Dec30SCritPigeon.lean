import Dec30SCritTransfer

/-! Elementary pigeonhole upper bounds for the two minima. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh

variable {P x u v : Vec} {q H : ℤ}

theorem ray_iff : Ray P q x ↔ ∃ a : ℤ, ∀ i, q ∣ x i - a*P i := by
  constructor
  · rintro ⟨a,w,rfl⟩
    exact ⟨a,fun i => ⟨w i,by simp⟩⟩
  · rintro ⟨a,e⟩
    choose w h using e
    exact ⟨a,w,by ext i; simp; linear_combination h i⟩

theorem UnitAt.cancel (f : UnitAt P q) {a : ℤ} (h : ∀ i, q ∣ a*P i) : q ∣ a := by
  obtain ⟨R,d⟩ := f
  have e : q ∣ a * dot R P := by
    rw [show a * dot R P = R 0 * (a * P 0) + R 1 * (a * P 1) + R 2 * (a * P 2) by
      unfold dot; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (h _) _)
      (dvd_mul_of_dvd_right (h _) _)) (dvd_mul_of_dvd_right (h _) _)
  rw [show a = a*dot R P - a*(dot R P-1) by ring]
  exact dvd_sub e (dvd_mul_of_dvd_right d _)

abbrev Box (H : ℤ) := Fin 3 → Fin (H+1).toNat

def point (x : Box H) : Vec := fun i => (x i).val

def stamp (hq : 0 < q) (a : ℤ) : Fin q.toNat :=
  ⟨(a%q).toNat,by have := Int.emod_lt_of_pos a hq; omega⟩

theorem stamp_dvd (hq : 0 < q) {a b : ℤ} (h : stamp hq a = stamp hq b) : q ∣ a-b := by
  apply Int.modEq_iff_dvd.mp
  have e := congrArg Fin.val h
  change (a%q).toNat=(b%q).toNat at e
  unfold Int.ModEq
  have := Int.emod_nonneg a hq.ne'
  have := Int.emod_nonneg b hq.ne'
  omega

theorem point_injective : Function.Injective (point (H:=H)) := by
  intro x y h
  ext i
  exact_mod_cast (show ((x i).val:ℤ) = ((y i).val:ℤ) from congrFun h i)

theorem box_small (x y : Box H) : sz (point x - point y) ≤ H := by
  apply bound
  intro i
  have hx := (x i).isLt
  have hy := (y i).isLt
  apply abs_le.mpr
  simp only [Pi.sub_apply,point]
  omega

theorem First.ray_upper (hq : 0 < q) (unit : UnitAt P q) (f : First (Ray P q) u) :
    sz u ^ 3 ≤ 8 * q^2 := by
  obtain ⟨H,hH,lo,hi⟩ := cube_root (q^2) (by positivity)
  let tag : Box H × Fin q.toNat → Fin 3 → Fin q.toNat := fun x j =>
    stamp hq (point x.1 j - (x.2.val:ℤ) * P j)
  have coll : ¬Function.Injective tag := by
    intro inj
    have k := Int.ofNat_le.mpr (Fintype.card_le_of_injective tag inj)
    simp only [Box,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg hq.le,
      Int.toNat_of_nonneg (by omega : 0 ≤ H+1)] at k
    have t := lo.trans_lt (pow_lt_pow_left₀ (by omega : H < H+1)
      (by omega) (by decide : (3:ℕ) ≠ 0))
    linarith [mul_lt_mul_of_pos_right t hq]
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨⟨x,a⟩,⟨y,b⟩,eq,ne⟩ := coll
  have hit (i) : q ∣ point x i - point y i - ((a.val:ℤ)-b.val)*P i := by
    rw [show point x i - point y i - ((a.val:ℤ)-b.val)*P i =
         (point x i-a.val*P i)-(point y i-b.val*P i) by ring]
    exact stamp_dvd hq (congrFun eq i)
  have nz : point x - point y ≠ 0 := by
    intro z
    have e := point_injective (sub_eq_zero.mp z)
    subst y
    have d := unit.cancel (a:=(a.val:ℤ)-b.val) (fun i => by simpa using hit i)
    have a1 := a.isLt
    have b1 := b.isLt
    have l := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    have hab : a=b := Fin.ext (by omega)
    exact ne (by rw [hab])
  have r := (f.shortest _ (ray_iff.mpr ⟨_,hit⟩) nz).trans (box_small _ _)
  exact (pow_le_pow_left₀ (sz_nonneg _) r 3).trans hi

theorem First.tan_upper (hq : 0 < q) (f : First (Tan P q) u) :
    sz u ^ 3 ≤ 8 * q := by
  obtain ⟨H,hH,lo,hi⟩ := cube_root q hq
  let tag : Box H → Fin q.toNat := fun x => stamp hq (dot (point x) P)
  have coll : ¬Function.Injective tag := by
    intro inj
    have k := Int.ofNat_le.mpr (Fintype.card_le_of_injective tag inj)
    simp only [Box,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,Int.toNat_of_nonneg hq.le,
      Int.toNat_of_nonneg (by omega : 0 ≤ H+1)] at k
    exact (lo.trans_lt (pow_lt_pow_left₀ (by omega : H < H+1)
      (by omega) (by decide : (3:ℕ) ≠ 0))).not_ge k
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨x,y,eq,ne⟩ := coll
  have hit : Tan P q (point x - point y) := by
    unfold Tan
    rw [show dot (point x - point y) P = dot (point x) P - dot (point y) P by simp [dot];ring]
    exact stamp_dvd hq eq
  have nz : point x - point y ≠ 0 := fun z => ne (point_injective (sub_eq_zero.mp z))
  have r := (f.shortest _ hit nz).trans (box_small _ _)
  exact (pow_le_pow_left₀ (sz_nonneg _) r 3).trans hi

#print axioms ray_iff
#print axioms UnitAt.cancel
#print axioms First.ray_upper
#print axioms First.tan_upper

end ThreeCubesResearch.SCrit

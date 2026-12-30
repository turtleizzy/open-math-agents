import Dec30SCritFibers

/-! A refined pigeonhole estimate for a shortest vector with a gap.
Each residue tag needs at most g additional slots along its line. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh

variable {q g H : ℤ} {u P : Vec} {L : Vec → Prop} {i : Fin 3}

def cell (i : Fin 3) (g : ℤ) {u : Vec} (nu : u ≠ 0)
    (x : Box (g*sz u-1)) : Fin g.toNat :=
  ⟨(point x i / sz u).toNat,by
    have k : point x i < g*sz u := by have := (x i).isLt; unfold point; omega
    have e := (Int.ediv_lt_iff_lt_mul (sz_pos nu)).mpr k
    have n : 0 ≤ point x i / sz u := Int.ediv_nonneg (Int.natCast_nonneg _) (sz_nonneg _)
    omega⟩

theorem Gap.cell_unique (f : Gap L u g) (hi : |u i| = sz u)
    {x y : Box (g*sz u-1)} (e : cell i g f.ne x = cell i g f.ne y)
    (d : L (point x-point y)) : x=y := by
  have c : cross u (point x-point y) = 0 := by
    by_contra b
    have k := (f.apart _ d b).trans (box_small _ _)
    omega
  have k := congrArg Fin.val e
  change (point x i / sz u).toNat = (point y i / sz u).toNat at k
  have nx : 0 ≤ point x i / sz u := Int.ediv_nonneg (Int.natCast_nonneg _) (sz_nonneg _)
  have ny : 0 ≤ point y i / sz u := Int.ediv_nonneg (Int.natCast_nonneg _) (sz_nonneg _)
  have t := bin_size (a:=point x i) (b:=point y i) (sz_pos f.ne) (by omega)
  change |(point x-point y) i| < sz u at t
  rw [along_line f.ne hi c] at t
  apply point_injective
  apply sub_eq_zero.mp
  by_contra z
  exact t.not_ge (f.shortest _ d z)

theorem Gap.ray_volume (hq : 0 < q) (hg : 0 < g) (unit : UnitAt P q)
    (f : Gap (Ray P q) u g) : g^2 * sz u^3 ≤ q^2 := by
  obtain ⟨i,hi⟩ := max_coord u
  let tag : Box (g*sz u-1) × Fin q.toNat → Fin g.toNat × (Fin 3 → Fin q.toNat) :=
    fun x => (cell i g f.ne x.1, fun j => stamp hq (point x.1 j-(x.2.val:ℤ)*P j))
  have inj : Function.Injective tag := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    have hit (j) : q ∣ point x j - point y j - ((a.val:ℤ)-b.val)*P j := by
      rw [show point x j - point y j - ((a.val:ℤ)-b.val)*P j =
           (point x j-a.val*P j)-(point y j-b.val*P j) by ring]
      exact stamp_dvd hq (congrFun (congrArg Prod.snd eq) j)
    have ex := f.cell_unique hi (congrArg Prod.fst eq) (ray_iff.mpr ⟨_,hit⟩)
    change x=y at ex
    subst y
    have d := unit.cancel (a:=(a.val:ℤ)-b.val) (fun j => by simpa using hit j)
    have a1 := a.isLt
    have b1 := b.isLt
    have l := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    have hab : a=b := Fin.ext (by omega)
    rw [hab]
  have k := Int.ofNat_le.mpr (Fintype.card_le_of_injective tag inj)
  simp only [Box,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg hq.le,
    Int.toNat_of_nonneg hg.le,sub_add_cancel,
    Int.toNat_of_nonneg (mul_nonneg hg.le (sz_nonneg u))] at k
  apply le_of_mul_le_mul_left _ (mul_pos hg hq)
  linear_combination k

theorem Gap.tan_volume (hq : 0 < q) (hg : 0 < g) (f : Gap (Tan P q) u g) :
    g^2 * sz u^3 ≤ q := by
  obtain ⟨i,hi⟩ := max_coord u
  let tag : Box (g*sz u-1) → Fin g.toNat × Fin q.toNat :=
    fun x => (cell i g f.ne x,stamp hq (dot (point x) P))
  have inj : Function.Injective tag := by
    intro x y eq
    have hit : Tan P q (point x-point y) := by
      unfold Tan
      rw [show dot (point x-point y) P = dot (point x) P-dot (point y) P by simp [dot];ring]
      exact stamp_dvd hq (congrArg Prod.snd eq)
    exact f.cell_unique hi (congrArg Prod.fst eq) hit
  have k := Int.ofNat_le.mpr (Fintype.card_le_of_injective tag inj)
  simp only [Box,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg hq.le,
    Int.toNat_of_nonneg hg.le,sub_add_cancel,
    Int.toNat_of_nonneg (mul_nonneg hg.le (sz_nonneg u))] at k
  apply le_of_mul_le_mul_left _ hg
  linear_combination k

#print axioms Gap.cell_unique
#print axioms Gap.ray_volume
#print axioms Gap.tan_volume

end ThreeCubesResearch.SCrit

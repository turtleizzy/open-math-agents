import Dec30QCDrawCross

/-! A collision in a box with one fixed coordinate interval and an extra finite label. -/
namespace ThreeCubesResearch.QC

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

namespace Draw

variable {q : ℕ} {a b D H L : ℤ} {u v n : Vec}

def slice (H L : ℤ) := H / L + 1

theorem slice_pos (h : 0 ≤ H) (l : 0 < L) : 0 < slice H L :=
  add_pos_of_nonneg_of_pos (Int.ediv_nonneg h l.le) one_pos

theorem slice_le (l : 0 < L) : slice H L * L ≤ H+L := by
  unfold slice
  linarith [Int.ediv_mul_le H l.ne']

def slot (x : ℤ) (l : 0 < L) (lo : 0 ≤ x) (hi : x ≤ H) :
    Fin (slice H L).toNat :=
  ⟨(x/L).toNat, by
    have le := Int.ediv_le_ediv l hi
    have z := Int.ediv_nonneg lo l.le
    unfold slice
    omega⟩

theorem nearby {x y : ℤ} (l : 0 < L) (lx : 0 ≤ x) (hx : x ≤ H)
    (ly : 0 ≤ y) (hy : y ≤ H) (e : slot x l lx hx = slot y l ly hy) :
    |x-y| < L := by
  have t := congrArg Fin.val e
  change (x/L).toNat=(y/L).toNat at t
  have eq : x/L = y/L := by
    have := Int.ediv_nonneg lx l.le
    have := Int.ediv_nonneg ly l.le
    omega
  have lo := Int.ediv_mul_le x l.ne'
  have hi := Int.lt_ediv_add_one_mul_self x l
  rw [eq] at lo hi
  apply abs_lt.mpr
  constructor <;> linarith [Int.ediv_mul_le y l.ne',Int.lt_ediv_add_one_mul_self y l]

theorem box (x : Grid H) (i : Fin 3) : 0 ≤ point x i ∧ point x i ≤ H := by
  have h := (x i).isLt
  unfold point
  omega

theorem collide (hq : 0 < q) (a b : ℤ) (h : 0 ≤ H) (l : 0 < L)
    (i : Fin 3) {A : Type} [Fintype A] (F : Grid H → A)
    (big : (q:ℤ) * slice H L * Fintype.card A < (H+1)^3) :
    ∃ x y : Grid H, let v := point x - point y
      v ≠ 0 ∧ ortho q a b v ∧ sz v ≤ H ∧ |v i| < L ∧ F x = F y := by
  let : NeZero q := ⟨hq.ne'⟩
  let f : Grid H → ZMod q × Fin (slice H L).toNat × A :=
    fun x => ((dot (point x) (dir a b) : ℤ),
      slot (point x i) l (box x i).1 (box x i).2, F x)
  have ni : ¬ Function.Injective f := by
    intro inj
    have e := Int.ofNat_le.mpr (Fintype.card_le_of_injective f inj)
    simp only [Grid,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,
      Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (slice_pos h l).le,
      Int.toNat_of_nonneg (by omega : 0 ≤ H+1)] at e
    linarith
  unfold Function.Injective at ni
  push Not at ni
  obtain ⟨x,y,eq,ne⟩ := ni
  have e := Prod.mk.inj eq
  have z := Prod.mk.inj e.2
  refine ⟨x,y,?_,?_,?_,nearby l (box x i).1 (box x i).2 (box y i).1 (box y i).2 z.1,z.2⟩
  · intro t
    have w := sub_eq_zero.mp t
    apply ne
    ext j
    have r := congrFun w j
    change ((x j).val:ℤ)=(y j).val at r
    exact_mod_cast r
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [show dot (point x - point y) (dir a b) =
      dot (point x) (dir a b) - dot (point y) (dir a b) by simp [dot]; ring,
      Int.cast_sub,sub_eq_zero]
    exact e.1
  · refine bound fun j => ?_
    rw [Pi.sub_apply, abs_le]
    have := box x j
    have := box y j
    omega

#print axioms collide

end Draw

end ThreeCubesResearch.QC

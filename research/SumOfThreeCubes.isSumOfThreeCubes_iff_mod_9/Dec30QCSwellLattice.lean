import Dec30QCSwellInterval
import Dec30QCDrawEscape

/-! Tangent-lattice transference without a unit coordinate. The grid is adapted from Draw.Grid. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Draw (slice slot box nearby slice_pos same_max)

def Limited (q : ℕ) (U : Vec) (D : ℤ) : Prop :=
  ∀ v w, (q:ℤ) ∣ polar v U → (q:ℤ) ∣ polar w U → cross v w ≠ 0 → D ≤ sz (cross v w)

def Narrowest (q : ℕ) (U v : Vec) : Prop :=
  (q:ℤ) ∣ polar v U ∧ v ≠ 0 ∧ ∀ w, (q:ℤ) ∣ polar w U → w ≠ 0 → sz v ≤ sz w

theorem Narrowest.apart (l : Narrowest q U V) (o : (q:ℤ) ∣ polar v U) (nv : v ≠ 0)
    {i : Fin 3} (hi : |V i| = sz V) (sm : |v i| < sz V) :
    cross V v ≠ 0 := fun h =>
  sm.not_ge ((l.2.2 _ o nv).trans (same_max h l.2.1 hi))

theorem minimum (hq : 0 < q) (U : Vec) : ∃ u, Narrowest q U u := by
  classical
  let A (k : ℕ) := ∃ v : Vec, (q:ℤ) ∣ polar v U ∧ v ≠ 0 ∧ sz v = k
  have ex : ∃ k, A k := by
    refine ⟨q,![(q:ℤ),0,0], ?_, ?_, ?_⟩
    · simp [polar]
    · intro h
      have j := congrFun h 0
      simp at j
      omega
    · simp [sz]
  obtain ⟨u,hu,h,e⟩ := Nat.find_spec ex
  refine ⟨u,hu,h,fun v hv nv => ?_⟩
  have s := sz_nonneg v
  have z : A (sz v).toNat := ⟨v,hv,nv,by omega⟩
  have j := Nat.find_min' ex z
  omega

theorem collision (hq : 0 < q) (U : Vec) (h : 0 ≤ H) (l : 0 < L)
    (i : Fin 3) {A : Type} [Fintype A] (F : Grid H → A)
    (big : (q:ℤ) * slice H L * Fintype.card A < (H+1)^3) :
    ∃ x y : Grid H, let v := point x - point y
      v ≠ 0 ∧ (q:ℤ) ∣ polar v U ∧ sz v ≤ H ∧ |v i| < L ∧ F x = F y := by
  let : NeZero q := ⟨hq.ne'⟩
  let f : Grid H → ZMod q × Fin (slice H L).toNat × A :=
    fun x => ((dot (point x) (Grad U) : ℤ),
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
  · change (q:ℤ) ∣ dot (point x - point y) (Grad U)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    rw [show dot (point x - point y) (Grad U) =
      dot (point x) (Grad U) - dot (point y) (Grad U) by simp [dot]; ring,
      Int.cast_sub,sub_eq_zero]
    exact e.1
  · refine bound fun j => ?_
    rw [Pi.sub_apply, abs_le]
    have := box x j
    have := box y j
    omega


#print axioms Narrowest.apart
#print axioms minimum
#print axioms collision
end
end Swell

end ThreeCubesResearch.QC

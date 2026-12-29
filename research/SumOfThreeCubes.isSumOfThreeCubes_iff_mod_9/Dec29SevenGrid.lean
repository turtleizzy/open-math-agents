import Dec29SevenRank
import Dec29FXMeshLevel

/-! A large box of points whose differences satisfy a prescribed linear congruence. -/
namespace ThreeCubesResearch.Seven

open Stride FX.Mesh Finset

def ker (q : ℕ) (J w : Vec) := (q:ℤ)∣dot w J

theorem largest {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] [DecidableEq β]
    (f : α → β) :
    ∃ U : Finset α, Fintype.card α ≤ Fintype.card β*U.card ∧
      ∀ x∈U, ∀ y∈U, f x=f y := by
  obtain ⟨b,_,m⟩ := exists_max_image univ (fun t => (univ.filter fun i => f i=t).card) univ_nonempty
  refine ⟨univ.filter fun i => f i=b,?_,fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  rw [←card_univ,card_eq_sum_card_image f univ]
  calc
    _ ≤ ∑ _ ∈ univ.image f, (univ.filter fun i => f i=b).card :=
      sum_le_sum fun i _ => m i (mem_univ _)
    _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (card_le_univ _)

theorem dense {q : ℕ} (p : 0< q) (J : Vec) (R : ℤ) (r : 0≤ R) :
    ∃ S : Finset Vec, (R+1)^3 ≤ (q:ℤ)*S.card ∧ (∀ x∈S, sz x≤ R) ∧
      (∀ x∈S, ∀ y∈S, ker q J (x-y)) := by
  let : NeZero q := ⟨p.ne'⟩
  let f : Grid R → ZMod q := fun x => ↑(dot (point x) J)
  obtain ⟨U,h,m⟩ := largest f
  have inj : Function.Injective (@point R) := by
    intro x y e
    ext i
    exact_mod_cast (show ((x i).val:ℤ)=((y i).val:ℤ) from congrFun e i)
  refine ⟨U.image point,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    simp only [Grid,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
    have l := Int.ofNat_le.mpr h
    push_cast at l
    rwa [Int.toNat_of_nonneg (by omega : (0:ℤ)≤ R+1)] at l
  · intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    apply bound
    intro i
    have g := (t i).isLt
    unfold point
    rw [abs_of_nonneg (by positivity)]
    omega
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    unfold ker
    rw [show dot (point a-point b) J=dot (point a) J-dot (point b) J by simp [dot];ring,
      ←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
    exact m _ ha _ hb

#print axioms dense

end ThreeCubesResearch.Seven

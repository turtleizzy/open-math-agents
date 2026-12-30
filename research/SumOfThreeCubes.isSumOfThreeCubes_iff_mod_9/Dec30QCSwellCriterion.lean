import Dec30QCSwellSupports

/-! A pointwise equivalent condition for the full signed theorem on three prescribed, disjoint, finite prime supports. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Search (F : Sets) (n : ℤ) : Prop :=
  ∃ T, Row n T ∧ Slow 1 3 T ∧ ∀ i, ∀ᶠ b in atTop,
    ∃ q, Supported (F.support i) q ∧ 2^(3*b^2) ≤ q ∧ q ≤ 2^(3*b^2+b) ∧
      ¬ Balanced (F.support i) b q (T q)

theorem constant_bad (F : Sets) (i : Fin 3) (nz : U ≠ 0) : ∀ᶠ b in atTop,
    ∃ q, Supported (F.support i) q ∧ 2^(3*b^2) ≤ q ∧ q ≤ 2^(3*b^2+b) ∧
      ¬ Balanced (F.support i) b q U := by
  obtain ⟨p,z⟩ := F.nonempty i
  filter_upwards [eventually_ge_atTop p,eventually_ge_atTop (2*slope (F.support i)+10),
    eventually_ge_atTop (sz (Grad U)).natAbs] with b h y a
  obtain ⟨q,s,k,w⟩ := in_band z (F.prime _ _ z) h
  refine ⟨q,s,k,w,?_⟩
  intro e
  have v : Grad U ≠ 0 := by
    obtain ⟨j,l⟩ := exists_coord nz
    exact fun t => pow_ne_zero 2 l (congrFun t j)
  have d : Track q 1 (Grad U) U := track_approx (D:=1) (fun j => by simp)
  have g := e.normal _ v d
  apply g.not_ge
  have r := width y
  rw [add_mul,mul_assoc] at r
  apply (Local.bound Nat.prime_two (Grad U)).size.trans
  push_cast
  apply pow_le_pow_right₀ (by decide)
  unfold root
  rw [add_mul,one_mul]
  omega

theorem search_iff (F : Sets) (n : ℤ) : IsSumOfThreeCubes n ↔ Search F n := by
  constructor
  · intro e
    obtain ⟨U,h,z⟩ := Local.nonzero_repr e
    refine ⟨fun _ => U,⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [h]⟩,
      ⟨sz U^3,0,?_⟩,fun i => constant_bad F i z⟩
    intro q hq
    exact le_mul_of_one_le_right (pow_nonneg (sz_nonneg _) _)
      (one_le_pow₀ (by exact_mod_cast hq))
  rintro ⟨T,row,s,w⟩
  by_contra no
  obtain ⟨i,t⟩ := F.usable row s no
  obtain ⟨a,g⟩ := eventually_atTop.1 (w i)
  obtain ⟨b,l,u⟩ := simultaneous row s no t a
  obtain ⟨q,v,x,y,d⟩ := g b l
  exact d (u _ v x y)

theorem reduction (F : Sets) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Search F n := by
  refine ⟨fun f n h => (search_iff F n).mp ((f n).mpr h),?_⟩
  intro f n
  exact ⟨mod_9_of_isSumOfThreeCubes n,fun h => (search_iff F n).mpr (f n h)⟩

#print axioms constant_bad
#print axioms search_iff
#print axioms reduction
end
end Swell

end ThreeCubesResearch.QC

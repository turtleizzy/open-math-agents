import Dec30QCSurgeTangent

/-! Pigeonholing on a rectangular box with one open endpoint. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Finset

theorem prism (d h q : ℕ) (dh : 0 < d) (hp : 0 < h)
    (size : q ≤ d*h*h) (qp : 0 < q) (a b c : ℤ) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ |x| < d ∧ |y| ≤ h ∧ |z| ≤ h ∧
      (q:ℤ) ∣ x*a+y*b+z*c := by
  let B := Icc (0:ℤ) h
  let D := Ico (0:ℤ) d
  let S := D ×ˢ B ×ˢ B
  let R := Ico (0:ℤ) q
  let f (x : ℤ × ℤ × ℤ) := x.1*a+x.2.1*b+x.2.2*c
  have n : R.card < S.card := by
    simp only [R,S,D,B,card_product,Int.card_Ico,Int.card_Icc,sub_zero,Int.toNat_natCast]
    apply size.trans_lt
    rw [mul_assoc d]
    apply Nat.mul_lt_mul_of_pos_left _ dh
    have k : h < ((h:ℤ)+1).toNat := by omega
    exact Nat.mul_lt_mul_of_pos_left k hp |>.trans_le (Nat.mul_le_mul_right _ k.le)
  have mem (x : ℤ × ℤ × ℤ) : f x % q ∈ R := Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  obtain ⟨x,u,y,v,z,w⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun x => f x % q) n (fun x _ => mem x)
  simp only [S,B,D,mem_product,mem_Ico,mem_Icc] at u v
  refine ⟨x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2,?_,abs_lt.mpr (by omega),
    abs_le.mpr (by omega),abs_le.mpr (by omega),?_⟩
  · by_contra! e
    exact z (Prod.ext (sub_eq_zero.mp e.1) (Prod.ext (sub_eq_zero.mp e.2.1)
      (sub_eq_zero.mp e.2.2)))
  rw [show (x.1-y.1)*a+(x.2.1-y.2.1)*b+(x.2.2-y.2.2)*c=f x-f y by unfold f;ring]
  exact Int.modEq_iff_dvd.mp (show f y ≡ f x [ZMOD (q:ℤ)] from w.symm)

#print axioms prism
end
end Surge

end ThreeCubesResearch.QC

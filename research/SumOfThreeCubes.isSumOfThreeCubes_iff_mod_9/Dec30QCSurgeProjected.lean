import Dec30QCSurgePartner

/-! A short gradient direction in a rational plane costs only the square root of the height of its normal. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem pick_digit (hp : p.Prime) (c : Box p h W) (u : W ≠ 0) :
    ∃ d, d ≤ h ∧ (p:ℤ)^d ≤ sz W ∧ Box p (d+1) W := by
  have z := sz_pos u
  let l := (sz W).natAbs
  let d := Nat.log p l
  have l0 : 0 < l := Int.natAbs_pos.mpr z.ne'
  have w : (l:ℤ)=sz W := by rw [show l=(sz W).natAbs by rfl,Int.natCast_natAbs,abs_of_pos z]
  have low : (p:ℤ)^d ≤ sz W := by
    rw [← w]
    exact_mod_cast Nat.pow_log_le_self p l0.ne'
  have t := (pow_le_pow_iff_right₀ (c 0).pp).mp (low.trans c.size)
  refine ⟨d,t,low,Box.of_size hp ?_⟩
  rw [← w]
  exact_mod_cast (Nat.lt_pow_succ_log_self hp.one_lt l).le

theorem shortest (hp : p.Prime) (c : Box p h W) (r : dot R W=1)
    (l : 3*h ≤ j) (u : (p:ℤ)^j ∣ polar W U) :
    ∃ v, v ≠ 0 ∧ Track p j v U ∧ Box p ((j+h+1)/2+4) v := by
  obtain ⟨d,t,b,m⟩ := pick_digit hp c (MeshContact.dot_ne r)
  let k := (j-d+1)/2
  obtain ⟨i,y⟩ := max_coord W
  obtain ⟨Z,z,x,a,g⟩ := narrow i hp (by unfold k;omega : d ≤ k) (by unfold k;omega : j ≤ d+k+k) U
  refine ⟨cross W Z,?_,Local.cross_track u g,(m.cross a).mono (by unfold k;omega)⟩
  intro e
  have w := MeshContact.primitive_multiple r (flip_cross e)
  have n : dot R Z ≠ 0 := fun t => z (by rw [w,t,zero_smul])
  rw [w,Pi.smul_apply,smul_eq_mul,abs_mul,y] at x
  have p0 := abs_pos.mpr n
  exact x.not_ge (b.trans (le_mul_of_one_le_left (sz_nonneg _) (by omega)))

theorem project (hp : p.Prime) (c : Box p h W) (r : W ≠ 0)
    (l : 3*h ≤ j) (u : (p:ℤ)^(j+h) ∣ polar W U) :
    ∃ v, v ≠ 0 ∧ Track p j v U ∧ Box p ((j+h+1)/2+4) v := by
  obtain ⟨x,N,R,xp,eq,d⟩ := MeshSharp.primitive r
  have y := c.cancel eq xp.ne'
  have g : Fit p h x := by
    refine ⟨hp,le_trans ?_ c.size⟩
    have t := sz_pos (MeshContact.dot_ne d)
    rw [eq,sc_sz]
    exact le_mul_of_one_le_right (abs_nonneg _) t
  apply shortest hp y d l
  rw [eq,show polar (x • N) U=x*polar N U by simp [polar];ring] at u
  exact g.cancel xp.ne' (by omega : h+j ≤ j+h) u

#print axioms pick_digit
#print axioms shortest
#print axioms project
end
end Surge

end ThreeCubesResearch.QC

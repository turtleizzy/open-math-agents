import Dec30QCReturnLog

/-! The gradient tracks any parallel integral vector and is nearly perpendicular to any annihilator of a short vector. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem swap_dot (A B : Vec) : dot A B=dot B A := by unfold dot;ring
theorem flip_cross (e : cross V W=0) : cross W V=0 := by
  rw [show cross W V= -cross V W by ext i;fin_cases i <;> simp [cross] <;> ring,e,neg_zero]

theorem Thin.track (e : Thin T p j v) : Track p j v (atDepth T p j) := by
  obtain ⟨x,y⟩ := e.line
  have u : Near p j v (x • Grad (atDepth T p j)) :=
    Near.of_dvd fun i => by rw [← Nat.cast_pow]; exact y i
  have k := u.crossL (Grad (atDepth T p j))
  rw [cross_smul,show ∀ V : Vec, cross V V=0 from fun V => by
    ext i;fin_cases i <;> simp [cross] <;> ring,smul_zero] at k
  exact k

theorem Thin.ann (e : Thin T p j v) (hp : p.Prime) (x : dot V v=0) :
    (p:ℤ)^(j/3) ∣ polar V (atDepth T p j) := by
  obtain ⟨i,y⟩ := exists_coord e.nz
  have k := (e.track.swap V).dvd i
  rw [swap_dot v,x,zero_smul,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    swap_dot (Grad _),mul_comm,zero_sub,dvd_neg] at k
  exact (e.box hp i).cancel y (by omega) k

theorem Thin.follow (e : Thin T p j v) (row : Row n T) (hp : p.Prime)
    (x : cross v W=0) (s : i ≤ j/3) : Track p i W (atDepth T p i) := by
  obtain ⟨k,y⟩ := exists_coord e.nz
  have z : v k • W=W k • v := by
    ext r
    exact (cross_coord x k r).trans (mul_comm _ _)
  have u : Track p (j/3) W (atDepth T p j) := by
    apply Near.of_dvd
    intro r
    have t := (Near.scale e.track (W k)).dvd r
    rw [← cross_smul,← z,cross_smul,Pi.smul_apply,smul_eq_mul,smul_zero,Pi.zero_apply,
      sub_zero] at t
    rw [Pi.zero_apply,sub_zero]
    exact (e.box hp k).cancel y (by omega) t
  exact u.transfer (deeper row hp (by omega : i ≤ j)).symm s

#print axioms Thin.follow
#print axioms Thin.ann
end
end Return

end ThreeCubesResearch.QC

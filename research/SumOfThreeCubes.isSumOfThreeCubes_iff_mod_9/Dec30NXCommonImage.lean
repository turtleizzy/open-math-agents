import Dec30NXCommonNear

/-! Adding or removing a near-one unit from a cubic norm image. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {n p m : ℤ} {k : ℕ} {A X Y : Eis}

theorem image_transfer (i : Image m n X) (e : EqE m X Y) : Image m n Y := by
  obtain ⟨a,b,c,f⟩ := i
  exact ⟨a,b,c,(e.symm.mul_left _).trans f⟩

theorem image_close (h : Prime p) (u : IsCoprime X.norm p) (i : Image (p^k) n X)
    (e : EqE (p^3) X Y) : Image (p^k) n Y := by
  obtain ⟨T,r⟩ := Sync.divide (u.pow_right (n:=k+3)) Y
  have a : EqE (p^3) 1 T :=
    Sync.unique u.pow_right (by
      rw [mul_one]
      exact e.trans (r.symm.of_dvd (pow_dvd_pow _ (by omega))))
  obtain ⟨U,f⟩ := near_cube h a k
  exact image_transfer (image_cube_mul i f) (r.of_dvd (pow_dvd_pow _ (by omega)))

theorem image_near (h : Prime p) (i : EqE (p^3) 1 X) (n : ℤ) : Image (p^k) n X :=
  image_close h (by simpa using (isCoprime_one_left : IsCoprime (1:ℤ) p)) (image_one _ _) i

theorem image_remove (h : Prime p) (i : EqE (p^3) 1 A)
    (e : EqE (p^k) X (A*Y)) (v : Image (p^k) n X) : Image (p^k) n Y := by
  obtain ⟨T,r⟩ := Sync.divide ((near_unit i).pow_right (n:=k+3)) 1
  have j : EqE (p^3) 1 T := by
    have s := (r.symm.of_dvd (pow_dvd_pow _ (by omega : 3≤k+3))).trans (i.symm.mul_right T)
    simpa using s
  obtain ⟨U,f⟩ := near_cube h j k
  apply image_transfer (image_cube_mul v f)
  apply (e.mul_right _).trans
  rw [mul_right_comm]
  simpa using (r.of_dvd (pow_dvd_pow _ (by omega : k≤k+3))).mul_right Y

#print axioms image_close
#print axioms image_remove

end Common

end ThreeCubesResearch.NX

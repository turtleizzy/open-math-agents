import Dec30QCThree
import Dec30QCResidue

/-! All integral images at a mark of valuation one satisfy the explicit
congruence for the parameter on the 81-adic residue class. -/
namespace ThreeCubesResearch.QC

open AGI.Quintic

variable {y m a b c r s k i j l : ℤ}

theorem value_ball (hy : 3∣y+1) (hp : 3^10∣pack P (y^3) (3*m)) :
    81 ∣ y^3-5*(3*m+4) := by
  have hy' : 9 ∣ y^3+1 := by
    have h := lift_cube (a:=y) (b:=-1) (by omega)
    norm_num at h
    omega
  obtain ⟨w,hw⟩ := hy'
  rw [← value_at,show y^3 = -1+9*w by omega] at hp
  have hs := short_mod w m
  have ht : 59049 ∣ short w m := by omega
  have hm : 3 ∣ m-1 := by
    have := test_one w m
    have := cube_residue m
    omega
  obtain ⟨u,hu⟩ := hm
  rw [show m=1+3*u by omega] at ht
  have hw' : 3∣w-1+u := by
    have := test_two w u
    have := cube_residue u
    have := cube_residue w
    omega
  obtain ⟨z,hz⟩ := hw'
  rw [show w=1-u+3*z by omega] at ht
  have := test_three z u
  have := cube_residue u
  have := cube_residue z
  omega

theorem representative (hu : ¬3∣b) (a : ℤ) : ∃ y : ℤ, 3^10∣a-y*b := by
  have hc : IsCoprime ((3:ℤ)^10) b :=
    (Int.prime_three.coprime_iff_not_dvd.mpr hu).pow_left
  obtain ⟨v,w,h⟩ := hc
  refine ⟨a*w,a*v,?_⟩
  linear_combination -a*h

private theorem pack_cast (x t : ℤ) :
    ((pack P x t : ℤ) : ZMod 59049) = pack P (x : ZMod 59049) t := by
  unfold pack P A B C D E G
  push_cast
  rfl

theorem cleared_ball (hb : ¬3∣b) (hs : ¬3∣s)
    (hy : 3 ∣ a+b) (hp : 3^10∣pNum a b (3*k) s) :
    81 ∣ a^3*s^3-5*(3*k+4*s^3)*b^3 := by
  obtain ⟨y,ha⟩ := representative hb a
  obtain ⟨m,hk⟩ := representative (unit_pow 3 hs) k
  have hy' : 3∣y+1 := by
    have ht : 3∣(y+1)*b := by
      rw [show (y+1)*b=y*b+b by ring]
      omega
    exact (Int.prime_three.dvd_or_dvd ht).resolve_right hb
  have hz : 3^10 ∣ b^36*s^15*pack P (y^3) (3*m) := by
    have he : (a:ZMod 59049) = y*b := by
      rw [← Int.cast_mul,ZMod.intCast_eq_intCast_iff]
      exact (Int.modEq_iff_dvd.mpr (by norm_num;omega : ((59049:ℕ):ℤ)∣a-y*b)).symm
    have hu : (k:ZMod 59049) = m*s^3 := by
      rw [← Int.cast_pow,← Int.cast_mul,ZMod.intCast_eq_intCast_iff]
      exact (Int.modEq_iff_dvd.mpr (by norm_num;omega : ((59049:ℕ):ℤ)∣k-m*s^3)).symm
    have ht : ((pNum a b (3*k) s : ℤ) : ZMod 59049) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by norm_num;omega)
    rw [cast_p] at ht
    push_cast at ht
    rw [he,hu,←mul_assoc (3:ZMod 59049) (m:ZMod 59049),p_clear] at ht
    have hw := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (b^36*s^15*pack P (y^3) (3*m)) 59049).mp (by
      rw [Int.cast_mul,pack_cast]
      push_cast
      exact ht)
    norm_num at hw
    omega
  have ht := value_ball hy' (cancel_unit (unit_mul (unit_pow 36 hb) (unit_pow 15 hs)) hz)
  have hf : 81∣a^3-(y*b)^3 := by
    rw [show a^3-(y*b)^3 = (a-y*b)*(a^2+a*(y*b)+(y*b)^2) by ring]
    exact dvd_mul_of_dvd_left (by omega : (81:ℤ)∣a-y*b) _
  rw [show a^3*s^3-5*(3*k+4*s^3)*b^3 = (a^3-(y*b)^3)*s^3 -
      (k-m*s^3)*(15*b^3)+(y^3-5*(3*m+4))*(s^3*b^3) by ring]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hf _)
      (dvd_mul_of_dvd_left (by omega : (81:ℤ)∣k-m*s^3) _)) (dvd_mul_of_dvd_left ht _)

theorem mark_ball (hab : IsCoprime a b)
    (hm : ¬3∣m) (hc : ¬3∣c) (hb : b≠0) (hr : r≠0) (hs : s≠0)
    (hrs : IsCoprime r s) (h : Image a b r s c m i j l) :
    ¬3∣s ∧ ¬3∣b ∧ 3∣a+b ∧ 81 ∣ a^3*s^3-5*(3*m*r^3+4*s^3)*b^3 := by
  obtain ⟨us,ub,ha,hp⟩ := three hab hm hc hb hr hs hrs h
  rw [mul_assoc 3 m (r^3)] at hp ⊢
  exact ⟨us,ub,ha,cleared_ball ub us ha hp⟩

#print axioms value_ball
#print axioms cleared_ball
#print axioms mark_ball

end ThreeCubesResearch.QC

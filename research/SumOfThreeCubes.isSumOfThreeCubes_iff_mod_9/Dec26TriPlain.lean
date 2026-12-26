import Dec26TriChoice

/-! A primitive factor with real reduction at three from a difference
of a cube and the level in the Eisenstein ring. -/
namespace ThreeCubesResearch.TriLift
open NormGrid EisensteinResidual QuadraticAlgebra NormLift

private theorem residue {n t y g a b : ℤ} (h : IsCoprime a b)
    (ha : t^3-3*t*y^2+y^3-n=g*a) (hb : 3*t*y*(t-y)=g*b) :
    ∃ w : ℤ, form a b ∣ n-w^3 := by
  have cp : IsCoprime b (form a b) := by
    rw [show form a b=a^2+(b-a)*b by unfold form; ring]
    exact h.symm.pow_right.add_mul_right_right _
  have cp3 := cp.symm.pow_right (n:=3)
  obtain ⟨r,s,he⟩ := cp
  let z := t*b-y*a
  have hz : form a b ∣ z^3-n*b^3 := by
    refine ⟨3*t*y^2*b-y^3*(a+b),?_⟩
    unfold z form
    linear_combination b^3*ha-a*b^2*hb
  have hx : form a b ∣ b*(r*z)-z := ⟨-s*z,by linear_combination z*he⟩
  refine ⟨r*z,cp3.dvd_of_dvd_mul_left ?_⟩
  have hy := ((Int.modEq_iff_dvd.mpr hx).pow 3).dvd
  convert dvd_neg.mpr (dvd_add hy hz) using 1
  ring

theorem large {a b : ℤ} (h : 2 ≤ |b|) : 1 < (pair a b).norm := by
  rw [norm_formula]
  dsimp [pair]
  have h4 : 4 ≤ b^2 := by
    rw [←sq_abs]
    nlinarith
  nlinarith [sq_nonneg (2*a-b)]

theorem plain {n : ℤ} (hn : n≠0) (hn' : n≠ -1) :
    ∃ a b : ℤ, Factor n (pair a b) ∧ 3 ∣ b ∧ 1 < (pair a b).norm := by
  let t := 6*n
  let y := n+1
  let x := t^3-3*t*y^2+y^3-n
  let z := 3*t*y*(t-y)
  have d (m : ℤ) (hm : m ∣ t) (hx : m ∣ x-1) : IsCoprime m x ∧ m ∣ z := by
    obtain ⟨u,hu⟩ := hx
    refine ⟨⟨-u,1,by linear_combination hu⟩,?_⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm _) _) _
  obtain ⟨cn,dn⟩ := d n (dvd_mul_left _ _) ⟨217*n^2+3*n+2-18*y^2,by dsimp [x,y,t]; ring⟩
  have h6 : (6:ℤ) ∣ x-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
    dsimp [x,y,t]
    push_cast
    exact (show ∀ v : ZMod 6, (6*v)^3-3*(6*v)*(v+1)^2+(v+1)^3-v-1=0 by decide) _
  obtain ⟨c6,d6⟩ := d 6 (dvd_mul_right _ _) h6
  have nz : z≠0 := by
    dsimp [z,t,y]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (by decide) hn))
      (by omega)) (by omega)
  obtain ⟨g,b,a,hb,ha,cp⟩ := TripleReciprocity.remove_gcd nz x
  have defact (m : ℤ) (hm : IsCoprime m x) (hd : m ∣ z) :
      m ∣ b ∧ IsCoprime m (pair a b).norm := by
    rw [ha] at hm
    rw [hb] at hd
    have db := hm.of_mul_right_left.dvd_of_dvd_mul_left hd
    refine ⟨db,?_⟩
    obtain ⟨u,hu⟩ := db
    rw [show (pair a b).norm=a^2+((b-a)*u)*m by rw [norm_formula,hu]; dsimp [pair]; ring]
    exact hm.of_mul_right_right.pow_right.add_mul_right_right _
  obtain ⟨db,c6f⟩ := defact 6 c6 d6
  have c3 := c6f.of_isCoprime_of_dvd_left (by decide : (3:ℤ) ∣ 6)
  have c24 := c6f.pow_left.of_isCoprime_of_dvd_left (by decide : (24:ℤ) ∣ 6^3)
  have cop := c24.mul_left (defact n cn dn).2
  refine ⟨a,b,⟨EisensteinCube.conjugates_coprime cp.symm ?_,cop,c3,?_⟩,
    (by decide : (3:ℤ) ∣ 6).trans db,large ?_⟩
  · rw [norm_formula] at c3
    exact c3
  · rw [norm_formula]
    exact residue (t:=t) (y:=y) cp.symm ha hb
  · have nb : b≠0 := fun e => nz (by rw [hb,e,mul_zero])
    have hv := Int.le_of_dvd (abs_pos.mpr nb) (show 6 ∣ |b| by simpa using db)
    omega

#print axioms plain
end ThreeCubesResearch.TriLift

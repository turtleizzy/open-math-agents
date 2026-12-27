import Dec27IDChoice

/-! Every admissible signed level has an explicit bounded rational representation
whose common denominator avoids six and an arbitrary prescribed integer. -/
namespace ThreeCubesResearch.ID.Sextic.Scale
open GUCone.Approx

variable {n m x y z d s b e w k r : ℤ}

def numBound (n m : ℤ) := 34*(|n|+1)^6*(108*m)^18
def denBound (n m : ℤ) := 9*(|n|+1)^4*(108*m)^15

private theorem num_control {p : ℤ} (hr : 9 ≤ 3*r) (hp : p=3*r*x)
    (hb : |p| ≤ 300*(budget n m)^6) : |x| ≤ numBound n m := by
  rw [hp,abs_mul,abs_of_pos (by omega : 0 < 3*r)] at hb
  rw [show numBound n m = 34*(budget n m)^6 by unfold numBound budget; ring]
  nlinarith only [hb, mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg x),
    show 0 ≤ (budget n m)^6 by positivity]

private theorem orient (hd : IsCoprime (6*m) d)
    (h : x^3+y^3+z^3=n*d^3) (hx : |x| ≤ numBound n m)
    (hy : |y| ≤ numBound n m) (hz : |z| ≤ numBound n m)
    (hd' : |d| ≤ denBound n m) :
    ∃ x y z d : ℤ, x^3+y^3+z^3=n*d^3 ∧ 0<d ∧ IsCoprime d (6*m) ∧
      d ≤ denBound n m ∧ |x| ≤ numBound n m ∧ |y| ≤ numBound n m ∧
        |z| ≤ numBound n m := by
  rcases lt_trichotomy 0 d with hp|hp|hp
  · exact ⟨x,y,z,d,h,hp,hd.symm,by simpa only [abs_of_pos hp] using hd',hx,hy,hz⟩
  · obtain ⟨u,v,hu⟩ := hd
    have h6 : 6*(u*m)=1 := by rw [← hp] at hu; linear_combination hu
    omega
  · have hc : IsCoprime (-d) (6*m) := by
      obtain ⟨u,v,hu⟩ := hd
      exact ⟨-v,u,by linear_combination hu⟩
    exact ⟨-x,-y,-z,-d,by linear_combination -h,by omega,hc,
      by simpa only [abs_of_neg hp] using hd',by simpa using hx,by simpa using hy,
      by simpa using hz⟩

theorem Parameters.extract (h : Parameters n m s b e w k r) :
    ∃ x y z d : ℤ, x^3+y^3+z^3=n*d^3 ∧ 0<d ∧ IsCoprime d (6*m) ∧
      d ≤ denBound n m ∧ |x| ≤ numBound n m ∧ |y| ≤ numBound n m ∧
        |z| ≤ numBound n m := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨d,hd⟩,hnd⟩ := h.three
  have h3 : ¬ 3 ∣ d := by
    intro hc
    exact hnd (hd.symm ▸ mul_dvd_mul_left (3*r) hc)
  have h2 : IsCoprime (2*m) d := h.hf.of_isCoprime_of_dvd_right
    ⟨3*r,by rw [hd,mul_comm]⟩
  have h6 : IsCoprime (6*m) d := by
    rw [show (6:ℤ)*m=3*(2*m) by ring]
    exact (coprime_three h3).mul_left h2
  have hs : IsCoprime (6*m) s := ⟨0,s,by rcases h.sign with h|h <;> rw [h] <;> ring⟩
  have hc := (hs.mul_right h.unit).mul_right h6
  have hr : 9 ≤ 3*r := by rcases h.val with h|h <;> omega
  have hr0 : 0 < 3*r := by omega
  have heq : x^3+y^3+z^3=n*(s*b*d)^3 := by
    have hu := identity e w k
    rw [hx,hy,hz,hd,h.eq] at hu
    apply mul_left_cancel₀ (pow_ne_zero 3 hr0.ne')
    rcases h.sign with h|h <;> rw [h] at hu ⊢ <;> linear_combination hu
  have hb : |s*b*d| ≤ denBound n m := by
    have hf := h.small.F_le h.scale
    have hh : b*F e w k=3*r*(b*d) := by rw [hd]; ring
    rw [hh,abs_mul,abs_of_pos hr0] at hf
    have hs' : |s|=1 := by rcases h.sign with h|h <;> rw [h] <;> decide
    rw [mul_assoc,abs_mul,hs',one_mul,
      show denBound n m = 9*(108*m)^3*(budget n m)^4 by unfold denBound budget; ring]
    nlinarith only [hf, mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg (b*d))]
  exact orient hc heq (num_control hr hx h.small.P_le) (num_control hr hy h.small.B_le)
    (num_control hr hz h.small.C_le) hb

theorem bounded (n m : ℤ) (hm : 0 < m) (h4 : n%9 ≠ 4) (h5 : n%9 ≠ 5) :
    ∃ x y z d : ℤ, x^3+y^3+z^3=n*d^3 ∧ 0<d ∧ IsCoprime d (6*m) ∧
      d ≤ 9*(|n|+1)^4*(108*m)^15 ∧ |x| ≤ 34*(|n|+1)^6*(108*m)^18 ∧
      |y| ≤ 34*(|n|+1)^6*(108*m)^18 ∧ |z| ≤ 34*(|n|+1)^6*(108*m)^18 := by
  obtain ⟨a,c,ha,hs,hc⟩ := part 6 hm.ne'
  have hc0 : 0 < |c| := abs_pos.mpr (right_ne_zero_of_mul (ha ▸ hm.ne' : a*c≠0))
  have hu : IsCoprime |c| 6 :=
    hc.symm.of_isCoprime_of_dvd_left ((abs_dvd c c).mpr (dvd_refl _))
  have hle : |c| ≤ m := Int.le_of_dvd hm ((abs_dvd c m).mpr ⟨a,by rw [ha,mul_comm]⟩)
  obtain ⟨s,b,e,w,k,r,hp⟩ := choose n |c| hc0 hu h4 h5
  obtain ⟨x,y,z,d,heq,hd,hd6,hb,hx,hy,hz⟩ := hp.extract
  have h6 : IsCoprime 6 d := hd6.symm.of_isCoprime_of_dvd_left (dvd_mul_right 6 |c|)
  have hcd : IsCoprime c d := hd6.symm.of_isCoprime_of_dvd_left
    (dvd_trans ((dvd_abs c c).mpr (dvd_refl _)) (dvd_mul_left |c| 6))
  have hgood : IsCoprime d (6*m) := by
    rw [ha]
    exact (h6.mul_left ((hs h6).mul_left hcd)).symm
  have hn : numBound n |c| ≤ numBound n m := by unfold numBound; gcongr
  have hd' : denBound n |c| ≤ denBound n m := by unfold denBound; gcongr
  exact ⟨x,y,z,d,heq,hd,hgood,hb.trans hd',hx.trans hn,hy.trans hn,hz.trans hn⟩

#print axioms Parameters.extract
#print axioms bounded

end ThreeCubesResearch.ID.Sextic.Scale

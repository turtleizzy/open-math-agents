import Mathlib

/-! The three cyclic denominator bounds have product dividing the same integer. -/
namespace ThreeCubesResearch.ID.Twist.Inverse

def width (g a : ℤ) : ℤ := g / (Int.gcd g a : ℤ)

theorem width_mul (g a : ℤ) : g = (Int.gcd g a:ℤ) * width g a := by
  unfold width
  rw [mul_comm]
  exact (Int.ediv_mul_cancel (Int.gcd_dvd_left g a)).symm

variable {g a b c U B C : ℤ}

theorem width_ne (hg : g ≠ 0) (a : ℤ) : width g a ≠ 0 :=
  right_ne_zero_of_mul ((width_mul g a) ▸ hg : (Int.gcd g a:ℤ)*width g a ≠ 0)

theorem denominator_dvd (hg : g ≠ 0) {J : ℤ} {q : ℚ} (he : (g:ℚ)*q = (a:ℚ)*J) :
    (q.den:ℤ) ∣ width g a := by
  obtain ⟨t,ht⟩ := Int.gcd_dvd_right g a
  have hc := show (Int.gcd g a:ℤ) ≠ 0 from
    left_ne_zero_of_mul ((width_mul g a) ▸ hg : (Int.gcd g a:ℤ)*width g a ≠ 0)
  have hg' : (g:ℚ) = (Int.gcd g a:ℚ) * width g a := by exact_mod_cast width_mul g a
  have ha' : (a:ℚ) = (Int.gcd g a:ℚ) * t := by exact_mod_cast ht
  rw [hg',ha',mul_assoc,mul_assoc] at he
  have hq := mul_left_cancel₀ (show (Int.gcd g a:ℚ) ≠ 0 by exact_mod_cast hc) he
  have hv : q.num * width g a = (q.den:ℤ) * (t*J) := by
    have hh : (q.num:ℚ) * width g a = (q.den:ℚ) * (t*J:ℚ) := by
      rw [← q.mul_den_eq_num]
      linear_combination (q.den:ℚ)*hq
    exact_mod_cast hh
  have hp : IsCoprime q.num (q.den:ℤ) := by
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using q.reduced
  exact hp.symm.dvd_of_dvd_mul_left ⟨t*J,hv⟩

private theorem triple_aux (hab : g ∣ a*b) (hbc : g ∣ b*c) (hca : g ∣ c*a)
    (habc : g^2 ∣ a*b*c) :
    g^2 ∣ (Int.gcd g a:ℤ) * (Int.gcd g b:ℤ) * (Int.gcd g c:ℤ) := by
  obtain ⟨l,hl⟩ := hab
  obtain ⟨m,hm⟩ := hbc
  obtain ⟨r,hr⟩ := hca
  obtain ⟨s,hs⟩ := habc
  rw [Int.gcd_eq_gcd_ab,Int.gcd_eq_gcd_ab,Int.gcd_eq_gcd_ab]
  generalize Int.gcdA g a = x
  generalize Int.gcdA g b = y
  generalize Int.gcdA g c = z
  generalize Int.gcdB g a = X
  generalize Int.gcdB g b = Y
  generalize Int.gcdB g c = Z
  refine ⟨g*x*y*z+a*X*y*z+b*Y*x*z+c*Z*x*y+l*X*Y*z+m*Y*Z*x+r*Z*X*y+s*X*Y*Z,?_⟩
  linear_combination g*X*Y*z*hl + g*Y*Z*x*hm + g*Z*X*y*hr + X*Y*Z*hs

theorem width_product (hg : g ≠ 0) (hd : g ∣ 3*U*B*C) :
    width g (3*U*B^2) * width g (3*B*C^2) * width g (3*C*U^2) ∣ g := by
  obtain ⟨t,ht⟩ := hd
  have hab : g ∣ (3*U*B^2)*(3*B*C^2) :=
    ⟨t*(3*B^2*C),by linear_combination 3*B^2*C*ht⟩
  have hbc : g ∣ (3*B*C^2)*(3*C*U^2) :=
    ⟨t*(3*C^2*U),by linear_combination 3*C^2*U*ht⟩
  have hca : g ∣ (3*C*U^2)*(3*U*B^2) :=
    ⟨t*(3*U^2*B),by linear_combination 3*U^2*B*ht⟩
  have habc : g^2 ∣ (3*U*B^2)*(3*B*C^2)*(3*C*U^2) := by
    refine ⟨g*t^3,?_⟩
    rw [show g^2*(g*t^3)=(g*t)^3 by ring,← ht]
    ring
  obtain ⟨s,hs⟩ := triple_aux hab hbc hca habc
  let a := 3*U*B^2
  let b := 3*B*C^2
  let c := 3*C*U^2
  have he : g^2*g = ((Int.gcd g a:ℤ)*(Int.gcd g b:ℤ)*(Int.gcd g c:ℤ)) *
      (width g a * width g b * width g c) := by
    rw [show g^2*g = g*g*g by ring]
    calc
      _ = ((Int.gcd g a:ℤ)*width g a) * ((Int.gcd g b:ℤ)*width g b) *
          ((Int.gcd g c:ℤ)*width g c) := by rw [← width_mul,← width_mul,← width_mul]
      _ = _ := by ring
  rw [show ((Int.gcd g a:ℤ)*(Int.gcd g b:ℤ)*(Int.gcd g c:ℤ))=g^2*s from hs] at he
  refine ⟨s,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hg)
  rw [he]
  change g^2*s*(width g a*width g b*width g c)=g^2*(width g a*width g b*width g c*s)
  ring

private theorem min_cube {x y z t : ℕ} (h : x*y*z ≤ t) :
    x^3 ≤ t ∨ y^3 ≤ t ∨ z^3 ≤ t := by
  by_cases hxy : x ≤ y
  · by_cases hxz : x ≤ z
    · exact Or.inl (le_trans (by rw [show x^3=x*x*x by ring]; gcongr) h)
    · right; right
      have hzx : z ≤ x := by omega
      have hzy := hzx.trans hxy
      exact le_trans (by rw [show z^3=z*z*z by ring]; gcongr) h
  · have hyx : y ≤ x := by omega
    by_cases hyz : y ≤ z
    · exact Or.inr (Or.inl (le_trans (by rw [show y^3=y*y*y by ring]; gcongr) h))
    · right; right
      have hzy : z ≤ y := by omega
      have hzx := hzy.trans hyx
      exact le_trans (by rw [show z^3=z*z*z by ring]; gcongr) h

theorem short_width (hg : g ≠ 0) (hd : g ∣ 3*U*B*C) :
    (width g (3*U*B^2)).natAbs^3 ≤ g.natAbs ∨
    (width g (3*B*C^2)).natAbs^3 ≤ g.natAbs ∨
    (width g (3*C*U^2)).natAbs^3 ≤ g.natAbs := by
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hg)
    (Int.natAbs_dvd_natAbs.mpr (width_product hg hd))
  rw [Int.natAbs_mul,Int.natAbs_mul] at h
  exact min_cube h

#print axioms denominator_dvd
#print axioms width_product
#print axioms short_width

end ThreeCubesResearch.ID.Twist.Inverse

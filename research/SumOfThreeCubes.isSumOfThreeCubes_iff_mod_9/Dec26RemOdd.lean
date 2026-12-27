import Dec26RemParity

/-! Residues modulo the odd part of s³−12N for an all-odd triple. -/
namespace ThreeCubesResearch.CuspRem.Parity

variable {m N s z d x v k w : ℤ}

theorem at_odd_part (he : 4*m+3*s*d^2+4*z^3=0)
    (hc : IsCoprime m (2*z)) :
    ∃ v k w : ℤ, z=m*k-3*s*v^2 ∧ d= -m*w-2*v*z ∧ IsCoprime m (6*s) := by
  have h2 := hc.of_mul_right_left
  have h1 := hc.of_mul_right_right
  have hs := hc.pow_right (n:=2)
  obtain ⟨a,b,h⟩ := hc
  let v := -b*d
  let w := -a*d
  have hd : d= -m*w-2*v*z := by unfold v w; linear_combination -d*h
  have dv : m ∣ z+3*s*v^2 := by
    apply hs.dvd_of_dvd_mul_left
    refine ⟨-(4+3*s*m*w^2+12*s*v*z*w),?_⟩
    rw [hd] at he
    linear_combination he
  obtain ⟨k,hk⟩ := dv
  have co : IsCoprime m (3*s) := by
    obtain ⟨A,B,hh⟩ := h1
    exact ⟨A+B*k,-B*v^2,by linear_combination hh-B*hk⟩
  exact ⟨v,k,w,by linear_combination hk,hd,
    by rw [show 6*s=2*(3*s) by ring];exact h2.mul_right co⟩

theorem setup (hx : Odd x) (hy : Odd (s-x)) (hz : Odd z)
    (he : 3*N=x^3+(s-x)^3+z^3) (hco : IsCoprime (s^3-12*N) z) :
    ∃ m v k w : ℤ, s^3-12*N=4*m ∧ z=m*k-3*s*v^2 ∧
      2*x-s= -m*w-2*v*z ∧ IsCoprime m (6*s) ∧ Odd N ∧ 2∣s := by
  have hn : Odd N := by
    have hh : Odd (x^3) := hx.pow
    have hi : Odd ((s-x)^3) := hy.pow
    have hj : Odd (z^3) := hz.pow
    rw [Int.odd_iff] at hh hi hj ⊢
    omega
  obtain ⟨r,hr⟩ : 2∣s := by rw [Int.odd_iff] at hx hy; omega
  let m := 2*r^3-3*N
  have hf : s^3-12*N=4*m := by unfold m; rw [hr];ring
  rw [hf] at hco
  have hm : IsCoprime m 2 := by
    apply IsCoprime.symm
    apply Int.prime_two.coprime_iff_not_dvd.mpr
    rw [Int.odd_iff] at hn
    unfold m
    omega
  have hd : 4*m+3*s*(2*x-s)^2+4*z^3=0 := by linear_combination -hf-4*he
  obtain ⟨v,k,w,hz',hd',hc⟩ := at_odd_part hd (hm.mul_right hco.of_mul_left_right)
  exact ⟨m,v,k,w,hf,hz',hd',hc,hn,⟨r,hr⟩⟩

theorem mod_four (hx : Odd x) (hy : Odd (s-x)) (hz : Odd z)
    (he : 3*N=x^3+(s-x)^3+z^3) {t : ℤ} (ht : Odd t) :
    4∣3*z-s^2*t+3*N*t^2+s := by
  have ha := cube hx
  have hb := cube hy
  have hc := cube hz
  have h₁ : 4∣s^2*t := by
    obtain ⟨r,hr⟩ : 2∣s := by rw [Int.odd_iff] at hx hy; omega
    exact ⟨r^2*t,by rw [hr];ring⟩
  obtain ⟨l,hl⟩ := square ht
  have h₂ : 4∣3*N*t^2-3*N := ⟨6*N*l,by linear_combination 3*N*hl⟩
  rw [Int.odd_iff] at hx hy
  omega

#print axioms setup
#print axioms mod_four

end ThreeCubesResearch.CuspRem.Parity

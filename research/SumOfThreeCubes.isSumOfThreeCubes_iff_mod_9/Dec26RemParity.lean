import Dec26RemCoprime

/-! The even branch of the quartic forces all three coordinates odd. -/
namespace ThreeCubesResearch.CuspRem
namespace Parity

variable {a b c N e s x y z : ℤ}

theorem square (hb : Odd b) : 8∣b^2-1 := by
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨l,hl⟩ := Int.two_dvd_mul_add_one j
  exact ⟨l,by linear_combination 4*hl⟩

theorem cube (hb : Odd b) : 8∣b^3-b := by
  obtain ⟨l,hl⟩ := square hb
  exact ⟨b*l,by linear_combination b*hl⟩

theorem Q_four (hb : Odd b) (hn : Odd N) (hs : 2∣s) :
    4∣Q N a b c s-(2*a+s) := by
  obtain ⟨j,rfl⟩ := hs
  obtain ⟨u,hu⟩ : Odd (9*N*b^2) := (Odd.mul (by norm_num [Int.odd_iff] : Odd (9:ℤ)) hn).mul hb.pow
  obtain ⟨w,hw⟩ : Odd (N*b^3) := hn.mul hb.pow
  refine ⟨9*N*(N*b*c^2+3*a^2*c)+a*u+j*(6*N^2*c^3+18*N*a*b*c+9*a^3+w)+
    3*j^2*(6*N*a*c^2+N*b^2*c+3*a^2*b),?_⟩
  unfold Q
  linear_combination 2*a*hu+2*j*hw

theorem P_eight (hb : Odd b) (hs : 2∣s) (ha : 2∣a) :
    8∣P N a b c s+N := by
  obtain ⟨j,rfl⟩ := hs
  obtain ⟨A,rfl⟩ := ha
  obtain ⟨v,hv⟩ := square hb
  obtain ⟨t,ht⟩ := hb
  obtain ⟨k,hk⟩ := Int.two_dvd_mul_add_one (j*c)
  refine ⟨-(3*N*A*c+N*v+3*j*A^2+j^2*A*b+N*(k+j*c*t)),?_⟩
  unfold P
  linear_combination -N*hv-4*N*j*c*ht-4*N*hk

theorem even_terms (hs : 2∣s) (h : quartic N a b c e s=0) :
    Odd N ∧ Odd b := by
  have h0 := congrArg (Int.castRingHom (ZMod 2)) h
  have hs' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hs
  simp [quartic,K,hs',show (12:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide] at h0
  constructor
  · rw [←Int.not_even_iff_odd,even_iff_two_dvd]
    intro hn
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hn
    simp [he] at h0
  · rw [←Int.not_even_iff_odd,even_iff_two_dvd]
    intro hb
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hb
    simp [he] at h0

theorem all_odd (hs : 2∣s) (h : quartic N a b c e s=0)
    (hz : P N a b c s=z) (hx : 3*N=x^3+(s-x)^3+z^3)
    (hd : Q N a b c s+e*(s^3-12*N)=3*(2*x-s)) :
    Odd x ∧ Odd (s-x) ∧ Odd z := by
  obtain ⟨hN,hb⟩ := even_terms hs h
  have hf : 4∣s^3-12*N := by
    obtain ⟨u,hu⟩ := hs
    exact ⟨2*u^3-3*N,by rw [hu]; ring⟩
  have hq := Q_four (a:=a) (c:=c) hb hN hs
  have he := hf.mul_left e
  have hZ : Odd z := by
    rw [←Int.not_even_iff_odd,even_iff_two_dvd]
    intro hz'
    rw [←hz] at hz'
    have hp := root_coprime h
    exact Int.prime_two.not_isUnit (hp.isUnit_of_dvd' ((by decide : (2:ℤ)∣4).trans hf) hz')
  have hX : Odd x := by
    rw [←Int.not_even_iff_odd,even_iff_two_dvd]
    intro h1
    have ha : 2∣a := by omega
    have hP := P_eight (N:=N) (c:=c) hb hs ha
    rw [hz] at hP
    have hZ' := cube hZ
    have hd₁ : 8∣x^3 := by simpa using pow_dvd_pow_of_dvd h1 3
    have hd₂ : 8∣(s-x)^3 := by simpa using pow_dvd_pow_of_dvd (dvd_sub hs h1) 3
    rw [Int.odd_iff] at hN
    omega
  exact ⟨hX,by rw [Int.odd_iff] at hX ⊢; omega,hZ⟩

#print axioms Q_four
#print axioms P_eight
#print axioms all_odd

end Parity
end ThreeCubesResearch.CuspRem

import Dec29GridDetBounds
import Dec29GridDetParameters

/-! An odd complementary parameter forces a large even factor. -/
namespace ThreeCubesResearch.GridDet

variable {k : ℕ} {m n a b g T W : ℤ}

theorem dyadic (hm : m=2^k) (r : ℤ) (hr : ¬2∣r) :
    IsCoprime (64*m^3) (r^2) := by
  have h : IsCoprime (2:ℤ) r := ⟨-(r/2),1,by omega⟩
  rw [show 64*m^3=2^(6+k*3) by rw [hm,pow_add,pow_mul];norm_num]
  exact h.pow_left.pow_right

theorem large_factor (hm : m=2^k) (hm2 : 2∣m) (ha : m∣a-1)
    (hb : 2*m∣b) (hg : 2*m∣g)
    (he : T+W=9*a) (h1 : T^2*W=8*n*b^3) (h2 : T*W^2=8*n^2*g^3) :
    64*m^3∣T ∨ 64*m^3∣W := by
  have hu := hm2.trans ha
  by_cases ht : 2∣T
  · have hw : ¬2∣W := by omega
    left
    apply (dyadic hm W hw).dvd_of_dvd_mul_right (y:=T)
    obtain ⟨s,rfl⟩ := hg
    rw [h2]
    exact ⟨n^2*s^3,by ring⟩
  right
  apply (dyadic hm T ht).dvd_of_dvd_mul_left (z:=W)
  obtain ⟨s,rfl⟩ := hb
  rw [h1]
  exact ⟨n*s^3,by ring⟩

theorem no_second (hm : m=2^k) (hp : 1 < m) (hn : n≠0)
    (ha : m∣a-1) (hb : 2*m∣b) (hg : 2*m∣g)
    (he : Y n a b g=J n a b) (hj : 0 < |J n a b|) (hl : |J n a b| < (m-1)^3) :
    b=0 ∧ g=0 := by
  have eq : 2*n*g^3-9*g*a*b+2*b^3=0 := by
    apply mul_left_cancel₀ hn
    unfold Y J at he
    linear_combination he
  by_cases hz : b=0
  · simp [hz,hn] at eq
    exact ⟨hz,eq⟩
  have hq : g≠0 := by
    intro h
    simp [h,hz] at eq
  obtain ⟨T,W,hs,h1,h2⟩ := companions hz hq eq
  have hd : 2∣m := by
    rw [hm]
    exact dvd_pow_self 2 (by intro h;rw [h,pow_zero] at hm;omega)
  have hne : T^2*W≠0 := by rw [h1];exact mul_ne_zero (mul_ne_zero (by decide) hn) (pow_ne_zero _ hz)
  have ht : T≠0 := by intro h; simp [h] at hne
  have hw : W≠0 := by intro h; simp [h] at hne
  have hq' := control (a:=a) (T:=T) (W:=W) hj (by unfold J;linear_combination -h1) hs
  have hp' : (m-1)^3 ≤ m^3 := (show Odd 3 by decide).strictMono_pow.monotone (by omega)
  have hj' := le_abs_self (64*m^3)
  rcases large_factor hm hd ha hb hg hs h1 h2 with h|h
  · have := abs_dvd ht h
    omega
  have := abs_dvd hw h
  omega

#print axioms dyadic
#print axioms large_factor
#print axioms no_second

end ThreeCubesResearch.GridDet

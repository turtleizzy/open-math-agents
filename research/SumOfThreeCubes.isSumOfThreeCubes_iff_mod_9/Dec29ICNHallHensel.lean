import Dec29ICNHallHom

/-! Explicit lifts at a composite modulus and at 3, for the homogeneous family. -/
namespace ThreeCubesResearch.ICN.Hall.Hom

def slope (a b : ℤ) := -39936*a^69*b^5

theorem taylor (a b t : ℤ) :
    ∃ u : ℤ, L a (b+t) = L a b + t*slope a b + t^2*u := by
  refine ⟨-6656*a^69*(15*b^4+20*b^3*t+15*b^2*t^2+6*b*t^3+t^4), ?_⟩
  unfold L slope
  ring

theorem compatible (a b c M : ℤ) (h : M ∣ c-b) :
    M ∣ L a c - L a b := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := taylor a b (M*t)
  rw [show c = b+M*t by omega,hu]
  exact ⟨t*slope a b + M*t^2*u,by ring⟩

private theorem slope_compatible (a b c M : ℤ) (h : M ∣ c-b) :
    M ∣ slope a c - slope a b := by
  unfold slope
  rw [←mul_sub]
  apply dvd_mul_of_dvd_right
  exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr h).pow 5)

theorem hensel (a b n M : ℤ) (hn : M ∣ n-L a b) (hd : IsCoprime (slope a b) M)
    (k : ℕ) : ∃ c : ℤ, M ∣ c-b ∧ M^(k+1) ∣ n-L a c := by
  induction k with
  | zero => exact ⟨b,by simp,by simpa using hn⟩
  | succ k ih =>
    obtain ⟨c,hc,v,hv⟩ := ih
    obtain ⟨r,s,h⟩ := hd
    obtain ⟨z,hz⟩ := slope_compatible a b c M hc
    obtain ⟨u,hu⟩ := taylor a c (M^(k+1)*r*v)
    have j : r*slope a c + (s-r*z)*M = 1 := by linear_combination h + r*hz
    refine ⟨c + M^(k+1)*r*v, ?_, (s-r*z)*v-M^k*(r*v)^2*u, ?_⟩
    · rw [show c+M^(k+1)*r*v-b = c-b+M*(M^k*r*v) by ring]
      exact dvd_add hc (dvd_mul_right _ _)
    linear_combination hv - hu - M^(k+1)*v*j

theorem compatible_three (a b c : ℤ) (k : ℕ) (h : (3:ℤ)^(k+1) ∣ c-b) :
    (3:ℤ)^(k+2) ∣ L a c - L a b := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := taylor a b (3^(k+1)*t)
  rw [show c = b+3^(k+1)*t by omega,hu]
  unfold slope
  exact ⟨-13312*a^69*b^5*t+3^k*t^2*u,by ring⟩

private theorem pow_nine {a : ℤ} (ha : 3 ∣ a-1) (j : ℕ) :
    (9:ℤ) ∣ a^(3*j)-1 := by
  obtain ⟨w,hw⟩ := ha
  have h : (9:ℤ) ∣ a^3-1 := by
    rw [show a = 1+3*w by omega]
    exact ⟨w+3*w^2+3*w^3,by ring⟩
  rw [pow_mul]
  simpa using Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr h).pow j)

theorem at_three (a n : ℤ) (ha : 3 ∣ a-1) (hn : 9 ∣ n-3) (k : ℕ) :
    ∃ b : ℤ, (3:ℤ)^(k+2) ∣ n-L a b := by
  have c : IsCoprime a (3:ℤ) := by
    obtain ⟨w,hw⟩ := ha
    exact ⟨1,-w,by linear_combination hw⟩
  obtain ⟨r,s,h⟩ :=
    (show IsCoprime (a^69) ((3:ℤ)^(k+2)) from c.pow_left.pow_right)
  have hr : (9:ℤ) ∣ r-1 := by
    obtain ⟨w,hw⟩ := (show (9:ℤ) ∣ a^69-1 from pow_nine ha 23)
    exact ⟨-r*w-s*3^k,by linear_combination h-r*hw⟩
  have dm : 9 ∣ r*n+a^6-1-3 := by
    have z : (9:ℤ) ∣ a^6-1 := pow_nine ha 2
    rw [show r*n+a^6-1-3 = (r-1)*n+(a^6-1)+(n-3) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hr _) z) hn
  obtain ⟨j,_,_,w,hw⟩ := lift false _ dm k
  refine ⟨3*j+2,a^69*w+s*n,?_⟩
  simp only [level,Bool.false_eq_true,↓reduceIte] at hw
  unfold L
  linear_combination a^69*hw - n*h

#print axioms taylor
#print axioms compatible
#print axioms hensel
#print axioms compatible_three
#print axioms at_three
end ThreeCubesResearch.ICN.Hall.Hom

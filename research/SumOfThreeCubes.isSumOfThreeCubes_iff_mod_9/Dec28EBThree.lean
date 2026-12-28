import Dec28EBResidue

namespace ThreeCubesResearch.BinaryContact

theorem obstruction {n p q x z : ℤ} (cp : IsCoprime p q)
    (inv : (left4 p q x z)^4+n*(h6 p q)^2*right4 p q x z=0)
    (dn : 3∣n) (u : ¬3∣x ∧ ¬3∣z ∧ ¬3∣x+z) : False := by
  have h3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  have dl : 3∣left4 p q x z := by
    apply h3.dvd_of_dvd_pow (n:=4)
    rw [show left4 p q x z ^4= -(n*(h6 p q)^2*right4 p q x z) by linear_combination inv]
    exact Int.dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dn _) _)
  obtain ⟨dh,nl⟩ := lift (slope cp u dl) u.2.2
  obtain ⟨l,el⟩ := dl
  obtain ⟨w,ew⟩ := dh
  obtain ⟨r,er⟩ := dn
  rw [el,ew,er] at inv
  have dj : 3∣l^4 := by
    refine ⟨-(r*w^2*right4 p q x z),?_⟩
    apply mul_left_cancel₀ (by decide : (81:ℤ)≠0)
    linear_combination inv
  obtain ⟨j,ej⟩ := h3.dvd_of_dvd_pow dj
  exact nl ⟨j,by rw [el,ej];ring⟩

theorem no_chart {n x y z : ℤ} (e : x^3+y^3+z^3=n) (dn : 3∣n) (nd : ¬9∣n) :
    ¬ Chart n x z := by
  intro h
  obtain ⟨_,_,cp,inv⟩ := h.inverse
  exact obstruction cp inv dn (units e dn nd)

theorem contact_excluded (n x y z : ℤ) (e : x^3+y^3+z^3=n) (dn : 3∣n) (nd : ¬9∣n)
    (a b c f d : ℚ) (h : a^3+c^3≠0)
    (h₁ : 3*(a^2*b+c^2*f)=a^3+c^3) (h₂ : 3*(a*b^2+c*f^2)=a^3+c^3)
    (hn : (n:ℚ)*(1-d)=a^3+c^3) (hx : (x:ℚ)=a+d*b) (hz : (z:ℚ)=c+d*f) :
    False := no_chart e dn nd ⟨a,b,c,f,d,⟨h₁,h₂,h⟩,hn,hx,hz⟩

#print axioms contact_excluded

end ThreeCubesResearch.BinaryContact

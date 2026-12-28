import Dec27IDCubicRow

/-! An exact near-cube condition on outputs of the cubic row. -/
namespace ThreeCubesResearch.IDCubic

theorem gap_identity (n r g h : ℤ) :
    h^3*U n r g h+M r g h^3*C n r g h=W n g h^2*K n r g h := by
  unfold U M W K A B C
  ring

theorem gap_exact {n r g h p q a : ℤ}
    (hd : C n r g h*p^3=U n r g h*q^3)
    (ha : a=h*p+q*M r g h) :
    C n r g h*(a^3-3*q*M r g h*a^2+3*q^2*M r g h^2*a)=
      q^3*W n g h^2*K n r g h := by
  rw [ha]
  linear_combination h^3*hd+q^3*gap_identity n r g h

private theorem gap_bound {c k q a m w u : ℤ} (hq : 0<q) (hw : w≠0)
    (e : c*(a^3-3*q*(m*w)*a^2+3*q^2*(m*w)^2*a)=q^3*(u*w)^2*k) :
    3*|a| *m^2*|c| ≤ 4*q*u^2*|k| := by
  have h : |c*a*((2*a-3*q*m*w)^2+3*(q*m*w)^2)|=|4*q^3*(u*w)^2*k| :=
    congrArg abs (show c*a*((2*a-3*q*m*w)^2+3*(q*m*w)^2)=4*q^3*(u*w)^2*k by
      linear_combination 4*e)
  have hp : 0≤(2*a-3*q*m*w)^2+3*(q*m*w)^2 := by positivity
  rw [abs_mul,abs_mul c a,abs_of_nonneg hp,abs_mul _ k,abs_of_nonneg (show 0≤4*q^3*(u*w)^2 by positivity)] at h
  apply le_of_mul_le_mul_left _ (show 0<q^2*w^2 by positivity)
  linear_combination h+|c| *|a| *sq_nonneg (2*a-3*q*m*w)

theorem gap {n r g h p q a m l w u : ℤ}
    (hd : C n r g h*p^3=U n r g h*q^3) (hc : IsCoprime p q) (hq : 0<q)
    (ha : a=h*p+q*M r g h) (hm : M r g h=m*w)
    (hw : W n g h=u*w) (hn : w≠0) (hl : g*m+h*l=u) :
    q^3∣C n r g h ∧ h∣q*u^2-a*m^2 ∧ 3*|a| *m^2*|C n r g h| ≤ 4*q*u^2*|K n r g h| := by
  constructor
  · exact hc.symm.pow_left.pow_right.dvd_of_dvd_mul_right
      (show q^3∣C n r g h*p^3 from hd.symm ▸ dvd_mul_left _ _)
  constructor
  · rw [ha,←hl]
    unfold M
    exact ⟨q*l*(2*g*m+h*l)+q*r*m^2-p*m^2,by ring⟩
  · have he := gap_exact hd ha
    rw [hm,hw] at he
    exact gap_bound hq hn he

#print axioms gap_identity
#print axioms gap_exact
#print axioms gap
end ThreeCubesResearch.IDCubic

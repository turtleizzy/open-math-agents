import Dec30NXTorSquare

/-! A Pell move can preserve any fixed congruence and arbitrarily increase the absolute first coordinate. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {D X Y M H : ℤ}

theorem move (D X Y U V : ℤ) (hu : U^2-D*V^2=1)
    (h1 : M ∣ U-1) (h2 : M ∣ V) :
    (U*X+D*V*Y)^2-D*(V*X+U*Y)^2=X^2-D*Y^2 ∧
    M ∣ U*X+D*V*Y-X ∧ M ∣ V*X+U*Y-Y := by
  refine ⟨by linear_combination (X^2-D*Y^2)*hu,?_,?_⟩
  · rw [show U*X+D*V*Y-X=(U-1)*X+V*(D*Y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  rw [show V*X+U*Y-Y=V*X+(U-1)*Y by ring]
  exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h1 _)

theorem unit {u v : ℤ} (hu : u≠0) (hv : v≠0) (hd : D=discr u v)
    (dp : 0<D) (mp : M≠0) (hp : 0≤H) :
    ∃ U V : ℤ, U^2-D*V^2=1 ∧ M ∣ U-1 ∧ M ∣ V ∧ H < |V| := by
  let r := M*(H+1)
  let b := r^2
  have rn : r≠0 := by unfold r;positivity
  have bn : 0<b := by unfold b;positivity
  have large : H<b := by
    unfold b r
    rw [mul_pow]
    nlinarith only [le_mul_of_one_le_left (sq_nonneg (H+1))
      (show 1≤M^2 by have h := sq_pos_of_ne_zero mp;omega),hp,sq_nonneg H]
  have dm : M ∣ b := dvd_pow (show M ∣ r from dvd_mul_right _ _) (by decide : (2:ℕ)≠0)
  have ns : ¬IsSquare (b^2*D) := by
    rw [hd,show b^2*discr u v=discr (r*u) (r*v) by unfold b discr;ring]
    exact nonsquare (mul_ne_zero rn hu) (mul_ne_zero rn hv)
  obtain ⟨x,y,h,yn⟩ := Pell.exists_of_not_isSquare (show 0<b^2*D by positivity) ns
  have xn : x≠0 := by
    intro e
    rw [e] at h
    nlinarith only [h,show 0≤b^2*D*y^2 by positivity]
  let U := x^2+D*(b*y)^2
  let V := b*(2*x*y)
  have mV : M∣V := dvd_mul_of_dvd_left dm _
  refine ⟨U,V,?_,?_,mV,?_⟩
  · unfold U V
    linear_combination (x^2-b^2*D*y^2+1)*h
  · rw [show U-1=b*(2*b*D*y^2) by unfold U;linear_combination h]
    exact dvd_mul_of_dvd_left dm _
  exact large.trans_le (Int.le_of_dvd (abs_pos.mpr (show V≠0 by unfold V; positivity))
    (by rw [dvd_abs];exact dvd_mul_right _ _))

theorem jump {u v : ℤ} (hu : u≠0) (hv : v≠0) (hd : D=discr u v)
    (dp : 0<D) (mp : M≠0) (hp : 0≤H) (X : ℤ) (hy : Y≠0) :
    ∃ Z W : ℤ, Z^2-D*W^2=X^2-D*Y^2 ∧ M ∣ Z-X ∧ M ∣ W-Y ∧ H < |Z| := by
  obtain ⟨U,V,h,m1,m2,hv⟩ := unit hu hv hd dp mp hp
  have vv : V≠0 := by intro e;rw [e,abs_zero] at hv;omega
  have big : H < |D*V*Y| := hv.trans_le (Int.le_of_dvd (by positivity)
    (by rw [abs_dvd_abs];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  by_cases e : H < |U*X+D*V*Y|
  · obtain ⟨i,j,k⟩ := move D X Y U V h m1 m2
    exact ⟨_,_,i,j,k,e⟩
  obtain ⟨i,j,k⟩ := move D X Y U (-V) (by simpa using h) m1 (dvd_neg.mpr m2)
  refine ⟨_,_,i,j,k,?_⟩
  rw [show U*X+D*(-V)*Y=U*X-D*V*Y by ring]
  have a := abs_le.mp (le_of_not_gt e)
  by_contra! f
  have t := abs_le.mp f
  apply not_le_of_gt big
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms move
#print axioms unit
#print axioms jump
end Toric

end ThreeCubesResearch.NX

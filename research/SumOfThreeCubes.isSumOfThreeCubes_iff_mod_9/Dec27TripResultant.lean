import Dec27TripGrid

/-! The squared denominator divides the output sum up to a factor depending only on the level. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

private theorem square_mod {k S a b c : ℤ} (ka : k ∣ a)
    (ks : k^2 ∣ b*S) (he : c=b-a) : k^2 ∣ c^2*S := by
  subst c
  obtain ⟨j,hj⟩ := ks
  obtain ⟨i,hi⟩ := ka
  refine ⟨j*(b-2*a)+i^2*S,?_⟩
  rw [hi]
  linear_combination (b-2*(k*i))*hj

variable {n h A M g k S W : ℤ} (r : Grid n h A M g k S W)
include r

theorem Grid.kS : k^2 ∣ 11664*n^4*S := by
  let a := A^3
  let u := n*h^3
  have kc : k^2 ∣ (5*u-4*a)*S := by
    apply (r.cop.symm.pow_left (m:=2) |>.pow_right (n:=2)).dvd_of_dvd_mul_right
    refine ⟨12*n*(n*h^3-A^3)-3*n*h*M^2*S,?_⟩
    have e := r.add
    unfold disc at e
    unfold a u
    linear_combination e
  have hd : k ∣ beta a u := r.denominator
  have ha : k^2 ∣ (108*a^2)^2*S := by
    refine square_mod (dvd_mul_of_dvd_right hd 25)
      (b:=(23*a-40*u)*(5*u-4*a)) ?_ (by unfold beta;ring)
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right kc _
  have hu : k^2 ∣ (27*u^2)^2*S := by
    refine square_mod (dvd_mul_of_dvd_right hd 4)
      (b:=(8*a-u)*(5*u-4*a)) ?_ (by unfold beta;ring)
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right kc _
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hu
  unfold a at hi
  unfold u at hj
  obtain ⟨e,f,hc⟩ := r.base.pow_left (m:=12) |>.pow_right (n:=12)
  refine ⟨e*i*n^4+16*f*j,?_⟩
  linear_combination e*n^4*hi+16*f*hj-11664*n^4*S*hc

#print axioms Grid.kS

end Return
end ThreeCubesResearch.NormPell.Trip

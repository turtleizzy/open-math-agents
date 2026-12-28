import Dec26GUTrace

/-!
Use primitive *gaps* to lift integral points of an elliptic quotient.
The unrestricted equivalence allows a content k including zero.
A sufficient criterion uses the single coprimality test on the abscissa.
-/

namespace ThreeCubesResearch.Dec27GE.Gap
open Dec26GU

def Point (n : ℤ) : Prop :=
  ∃ s k M g T : ℤ, 9*n = s^3 + 6*s*k^2*M - k^3*T ∧
    T^2 = 4*M^3-27*g^2 ∧ IsCoprime M g ∧ (3 ∣ M → 27 ∣ T)

theorem translate (x k u v : ℤ) :
    9*(x^3+(x-k*v)^3+(x+k*u)^3) =
    (3*x+k*(u-v))^3+6*(3*x+k*(u-v))*k^2*shape u v+k^3*discRoot u v := by
  unfold shape discRoot
  ring

theorem of_sum {x y z n : ℤ} (h : x^3+y^3+z^3=n) : Point n := by
  obtain ⟨k,u,v,cp,hu,hv⟩ := normalize (z-x) (x-y)
  refine ⟨3*x+k*(u-v),k,shape u v,prod u v,-discRoot u v,?_,?_,primitive cp,?_⟩
  · rw [← h, show y=x-k*v by omega, show z=x+k*u by omega]
    linear_combination translate x k u v
  · rw [neg_sq]
    exact disc _ _
  · intro e
    exact dvd_neg.mpr (ramification e)

theorem lift {s k u v n : ℤ}
    (h : 9*n = s^3+6*s*k^2*shape u v+k^3*discRoot u v) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  have div : (3:ℤ) ∣ s-k*(u-v) := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    refine ⟨3*n-2*s*k^2*shape u v-k^3*(u-v)*shape u v-s*k*(u-v)*(s-k*(u-v)),?_⟩
    unfold shape discRoot at *
    linear_combination -h
  obtain ⟨x,hx⟩ := div
  refine ⟨x,x-k*v,x+k*u,?_⟩
  have e := translate x k u v
  rw [show 3*x+k*(u-v)=s by omega,← h] at e
  omega

theorem to_sum {n : ℤ} (p : Point n) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨s,k,M,g,T,h,hd,cp,ram⟩ := p
  obtain ⟨u,v,rfl,rfl⟩ := primitive_split cp hd ram
  have e : (T+discRoot u v)*(T-discRoot u v)=0 := by
    linear_combination hd - disc u v
  rcases mul_eq_zero.mp e with e|e
  · apply lift (s:=s) (k:=k) (u:=u) (v:=v)
    linear_combination h - k^3*e
  · apply lift (s:=s) (k:=k) (u:=v) (v:=u)
    unfold shape discRoot at *
    linear_combination h - k^3*e

theorem sum_iff (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔ Point n :=
  ⟨by rintro ⟨_,_,_,h⟩; exact of_sum h, to_sum⟩

/-- At k=1 one coprimality test is sufficient. -/
theorem lift_primitive {s M g n : ℤ}
    (h : (s^3+6*s*M-9*n)^2+27*g^2=4*M^3)
    (cp : IsCoprime M (s^3-9*n)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  apply to_sum
  refine ⟨s,1,M,g,s^3+6*s*M-9*n,by ring,by linarith,?_,?_⟩
  · obtain ⟨u,v,hv⟩ := (show IsCoprime M ((s^3-9*n)^2) from cp.pow_right)
    refine ⟨u+v*(4*M^2-12*s*(s^3-9*n)-36*s^2*M),-27*v*g,?_⟩
    linear_combination hv - v*h
  · intro e
    have b : (3:ℤ) ∣ s^3-9*n := by
      obtain ⟨w,hw⟩ := e
      rw [hw] at h
      apply Int.prime_three.dvd_of_dvd_pow (n:=2)
      exact ⟨36*w^3-12*s*w*(s^3-9*n)-108*s^2*w^2-9*g^2,by linear_combination h⟩
    exact (Int.prime_three.not_isUnit (cp.isUnit_of_dvd' e b)).elim

/-- Integral parameters on an order-nine family after translation. -/
theorem lift_nine {s k M L g n : ℤ}
    (h : 9*n=s^3+6*s*k^2*M-k^3*(2*L+3*g))
    (norm : L^2+3*L*g+9*g^2=M^3)
    (cp : IsCoprime L g) (ram : 3 ∣ M → 27 ∣ 2*L+3*g) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨u,v,hv⟩ := (show IsCoprime (L^2) g from cp.pow_left)
  apply to_sum
  refine ⟨s,k,M,g,2*L+3*g,h,?_,?_,ram⟩
  · linear_combination 4*norm
  · exact ⟨u*M^2,v-3*u*(L+3*g),by linear_combination hv-u*norm⟩

#print axioms sum_iff
#print axioms lift_primitive
#print axioms lift_nine

end ThreeCubesResearch.Dec27GE.Gap

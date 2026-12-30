import Dec30NXKlein

/-! A coprime ratio of differences gives a polynomial chart on the singular cubic in characteristic three. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

def PrimeToAll (x y z : F[X]) := ∀ h, h ∣ x → h ∣ y → h ∣ z → IsUnit h

variable {x y z a b d : F[X]}

theorem eqn (e : phi x y z=0) :
    x*((y-x)+(z-x))^2+(y-x)*(z-x)^2=0 := by
  unfold phi at e
  linear_combination e - x^2*(y+z-x)*zeroF

theorem split (p : phi x y z=0) (h : y-x=d*a) (k : z-x=d*b)
    (hd : d≠0) (ab : IsCoprime a b) :
    ∃ g : F[X], d=g*(a+b)^2 ∧ x= -g*a*b^2 := by
  have e := eqn p
  rw [h,k] at e
  have r : x*(a+b)^2+d*a*b^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination e
  have i : IsCoprime ((a+b)^2) (a*b^2) := by
    have s : IsCoprime (a+b) a := by
      obtain ⟨u,v,q⟩ := ab
      exact ⟨v,u-v,by linear_combination q⟩
    have t : IsCoprime (a+b) b := by
      obtain ⟨u,v,q⟩ := ab
      exact ⟨u,v-u,by linear_combination q⟩
    exact (s.mul_right t.pow_right).pow_left
  have j : (a+b)^2 ∣ d := i.dvd_of_dvd_mul_right
    ⟨-x,by linear_combination r⟩
  obtain ⟨g,q⟩ := j
  have hn : (a+b)^2≠0 := by intro u;rw [u,zero_mul] at q;exact hd q
  refine ⟨g,by rw [q,mul_comm],?_⟩
  apply mul_right_cancel₀ hn
  linear_combination r - a*b^2*q

theorem cube_unit {g : F[X]} (h : IsUnit g) : g^3=g := by
  obtain ⟨r,_,rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [←map_pow,show r^3=r by exact (show ∀ t : F, t^3=t by decide) r]

theorem piece (p : phi x y z=0) (h : y-x=d*a) (k : z-x=d*b)
    (hd : d≠0) (ab : IsCoprime a b) (pr : PrimeToAll x y z) :
    ∃ i j : F[X], x=U i j ∧ y=V i j ∧ z=W i j := by
  obtain ⟨g,f,eq⟩ := split p h k hd ab
  have cp : IsUnit g := by
    apply pr
    · exact ⟨-a*b^2,by linear_combination eq⟩
    · exact ⟨a*((a+b)^2-b^2),by linear_combination h+eq+a*f⟩
    exact ⟨b*((a+b)^2-a*b),by linear_combination k+eq+b*f⟩
  have q := cube_unit cp
  refine ⟨g*a,g*(a+b),?_,?_,?_⟩
  · unfold U
    linear_combination eq + a*b^2*q
  · unfold V
    linear_combination h+eq+a*f+a^2*(2*a+b)*q+g*a^2*(a+b)*zeroF
  unfold W
  linear_combination k+eq+b*f-b*(2*a+b)^2*q-g*a*b*(a+b)*zeroF


theorem chart (p : phi x y z=0) (xn : x≠0) (pr : PrimeToAll x y z) :
    ∃ i j : F[X], x=U i j ∧ y=V i j ∧ z=W i j := by
  by_cases h : z-x=0
  · have e := eqn p
    simp only [h,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at e
    have q := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left xn))
    have r := sub_eq_zero.mp h
    subst y z
    have b := cube_unit (pr x (dvd_refl _) (dvd_refl _) (dvd_refl _))
    exact ⟨-x,0,by unfold U;linear_combination -b,
      by unfold V;linear_combination -b,by unfold W;linear_combination -b⟩
  have g : GCDMonoid.gcd (y-x) (z-x)≠0 := gcd_ne_zero_of_right h
  exact piece p
    (EuclideanDomain.mul_div_cancel' g (gcd_dvd_left _ _)).symm
    (EuclideanDomain.mul_div_cancel' g (gcd_dvd_right _ _)).symm g
    (isCoprime_div_gcd_div_gcd h) pr

#print axioms chart

#print axioms split
#print axioms piece
end Klein

end ThreeCubesResearch.NX

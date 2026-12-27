import Dec26GUFlexInverse
import Dec26GUProduct
import PrimeDirectionPairContent

/-! If h,g are integral in a flex transfer, every prime dividing the
denominator of w is 1 modulo 3.  No exception for the pair sum is needed. -/

namespace ThreeCubesResearch.GUFlex

variable {h g a b : ℤ} {c v k w : ℚ}

theorem monic {A B : ℤ} {x : ℚ} (e : x^2+A*x+B=0) : ∃ t : ℤ, (t:ℚ)=x := by
  apply Dec26GU.rat_root (s:=A^2-B) (b:=A*B)
  push_cast
  linear_combination (x-A)*e

structure Reduced (a b : ℤ) (w : ℚ) : Prop where
  na : a≠0
  nb : b≠0
  cp : IsCoprime a b
  eq : (b:ℚ)*w=a

structure Lift (a b h g t : ℤ) (k : ℚ) : Prop where
  eq : (t:ℚ)=a*b*(2*k)
  poly : t^2+(a^2+b^2*h)*t+a*(a^3+2*a*b^2*h+b^3*g)=0

theorem Join.lift (j : Join h g c v k w) (r : Reduced a b w) :
    ∃ t : ℤ, Lift a b h g t k := by
  have e : ((a:ℚ)*b*(2*k))^2+((a^2+b^2*h:ℤ):ℚ)*(a*b*(2*k))+
      ((a*(a^3+2*a*b^2*h+b^3*g):ℤ):ℚ)=0 := by
    push_cast
    rw [←r.eq]
    linear_combination (b:ℚ)^4*w*j.polynomial
  obtain ⟨t,ht⟩ := monic e
  refine ⟨t,ht,?_⟩
  rw [←ht] at e
  exact_mod_cast e

variable {t : ℤ}

theorem Lift.norm_eq (l : Lift a b h g t k) :
    t^2+a^2*t+(a^2)^2=b^2*(-h*t-2*a^2*h-a*b*g) := by
  linear_combination l.poly

theorem Lift.cp (l : Lift a b h g t k) (r : Reduced a b w) :
    IsCoprime t b := by
  obtain ⟨i,j,e⟩ := (show IsCoprime (a^4) b from r.cp.pow_left)
  exact ⟨-i*(t+a^2),j+i*b*(-h*t-2*a^2*h-a*b*g),by
    linear_combination e-i*l.norm_eq⟩

theorem Lift.not_three (l : Lift a b h g t k) (r : Reduced a b w) :
    ¬(3:ℤ) ∣ b := by
  rintro ⟨d,hd⟩
  have e : 3∣(t-a^2)^2 := by
    refine ⟨3*d^2*(-h*t-2*a^2*h-a*b*g)-a^2*t,?_⟩
    linear_combination l.norm_eq + (b+3*d)*(-h*t-2*a^2*h-a*b*g)*hd
  obtain ⟨m,hm⟩ := Int.prime_three.dvd_of_dvd_pow e
  have ea : 3∣(a^2)^2 := by
    refine ⟨d^2*(-h*t-2*a^2*h-a*b*g)-a^2*m-m^2,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination l.norm_eq + (b+3*d)*(-h*t-2*a^2*h-a*b*g)*hd -
      (t+2*a^2+3*m)*hm
  exact Int.prime_three.not_isUnit (r.cp.isUnit_of_dvd'
    (Int.prime_three.dvd_of_dvd_pow (Int.prime_three.dvd_of_dvd_pow ea)) ⟨d,hd⟩)

theorem Lift.split (l : Lift a b h g t k) (r : Reduced a b w)
    {p : ℕ} (hp : p.Prime) (dv : (p:ℤ)∣b) :
    p%3=1 := by
  have pi := Nat.prime_iff_prime_int.mp hp
  have nz : p%3≠0 := by
    intro e
    have he : 3=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (by omega)
    subst p
    exact l.not_three r dv
  have ne : p%3≠2 := by
    intro e
    have q : (p:ℤ)^1 ∣ InertResidualFactors.Q (-t) (a^2) := by
      rw [show InertResidualFactors.Q (-t) (a^2)=t^2+a^2*t+(a^2)^2 by
        unfold InertResidualFactors.Q
        ring, l.norm_eq,pow_one]
      exact dvd_mul_of_dvd_left (dvd_pow dv (by decide)) _
    have da := PrimeDirectionPairContent.inert_norm hp e (-t) (a^2) 1 q
    rw [pow_one] at da
    exact pi.not_isUnit (r.cp.isUnit_of_dvd'
      (pi.dvd_of_dvd_pow (pi.dvd_of_dvd_pow da)) dv)
  omega

#print axioms Join.lift
#print axioms Lift.cp
#print axioms Lift.split

end ThreeCubesResearch.GUFlex

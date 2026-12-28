import Dec28XSTriPairTail

/-! Consequences of the pair classification for short binary cubic lifts. -/
namespace ThreeCubesResearch.XS.Tri.Six

variable {J r : ℕ} {n : ℤ}

theorem Paired.binary (p : Paired n J r) :
    ∃ s z : ℤ, |s|<3^J ∧ 2*|z|<3^J ∧ (3:ℤ)^(2*r+1)∣4*n-s^3-4*z^3 := by
  obtain ⟨a,b,c,ha,hb,hc,d,t,e⟩ := p
  refine ⟨a+b,c,(abs_add_le a b).trans_lt (by omega),hc,?_⟩
  have h := cast_dvd.mpr d
  rw [Int.cast_sub] at h
  obtain ⟨u,hu⟩ := dvd_add h
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (le_max_right J r)) (2*t))
  apply cast_dvd.mp
  refine ⟨((a:ℤ_[3])+b)*u^2,?_⟩
  push_cast
  rw [e,pow_succ _ (2*r),Nat.mul_comm 2 r,pow_mul,show
    ((3:ℤ_[3])^r)^2*3*((a+b)*u^2)=3*(a+b)*((3:ℤ_[3])^r*u)^2 by ring,←hu]
  ring

theorem binary_obstruction (hn : 27∣n+6) (hJ : 2≤J) (hr : 2≤r)
    (g : Strong n J (r+1)) :
    Small n J ∨ ∃ s z : ℤ, |s|<3^J ∧ 2*|z|<3^J ∧ (3:ℤ)^(2*r+1)∣4*n-s^3-4*z^3 :=
  (extract hn hJ hr g).imp_right Paired.binary

def Diagonal (n : ℤ) (J r : ℕ) : Prop :=
  ∃ a c : ℤ, 2*|a|<3^J ∧ 2*|c|<3^J ∧ ∃ t : ℤ_[3],
    (n:ℤ_[3])=2*a^3+c^3+6*a*(3^r*t)^2

theorem diagonal_iff (hn : 27∣n+6) (hJ : 2≤J) (low : J≤r) :
    Strong n J (r+1) ↔ Small n J ∨ Diagonal n J r := by
  rw [paired_iff hn hJ (hJ.trans low)]
  refine or_congr_right ⟨?_,?_⟩
  · rintro ⟨a,b,c,ha,hb,hc,d,t,e⟩
    have ab := sub_eq_zero.mp (Exchange.divisibility ((pow_dvd_pow _ low).trans d)
      ((abs_sub _ _).trans_lt (by omega)))
    subst b
    rw [max_eq_right low] at e
    exact ⟨a,c,ha,hc,t,by linear_combination e⟩
  · rintro ⟨a,c,ha,hc,t,e⟩
    exact ⟨a,a,c,ha,ha,hc,by simp,t,by rw [max_eq_right low]; linear_combination e⟩

#print axioms binary_obstruction
#print axioms diagonal_iff
end ThreeCubesResearch.XS.Tri.Six

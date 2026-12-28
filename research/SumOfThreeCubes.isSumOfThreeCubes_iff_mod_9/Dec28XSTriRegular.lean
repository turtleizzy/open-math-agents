import Dec28XSTriBinaryCriterion

/-! The regular alternative reduces to one finite congruence, because
the normalized exchange derivative is a unit. -/
namespace ThreeCubesResearch.XS.Tri.Six

open Polynomial

variable {J r : ℕ} {n : ℤ}

def Regular (n : ℤ) (J r : ℕ) : Prop :=
  ∃ a b c u : ℤ, ∃ d : ℕ, 2*|a|<3^J ∧ 2*|b|<3^J ∧ 2*|c|<3^J ∧
    ¬3∣a+b ∧ ¬3∣u ∧ r≤d ∧ d<J ∧ a-b=3^d*u ∧ (3:ℤ)^(J+d+1)∣n-(a^3+b^3+c^3)

def Critical (n : ℤ) (J r : ℕ) : Prop :=
  ∃ a c v : ℤ, ∃ d : ℕ, 2*|a|<3^J ∧ 2*|c|<3^J ∧ ¬3∣a ∧ max J r≤d ∧
    n=2*a^3+c^3+3^(2*d+1)*v ∧ 3∣v-2*a

theorem solve_quadratic {a b : ℤ} (ha : ¬3∣a) (hb : 3∣b) (v : ℤ) :
    ∃ t : ℤ_[3], ((a:ℤ_[3])+b*t)*t=v := by
  let f : ℤ[X] := (C a+C b*X)*X-C v
  have e : f.eval (a*v)=(a+b*(a*v))*(a*v)-v := by simp [f]
  have d : f.derivative.eval (a*v)=a+2*b*(a*v) := by
    simp [f,derivative_mul,derivative_add]
    ring
  have g : 3∣(a+b*(a*v))*(a*v)-v := by
    convert! dvd_add (dvd_mul_of_dvd_left (unit_sq ha) v)
      (dvd_mul_of_dvd_left hb ((a*v)^2)) using 1
    ring
  have p : ¬3∣a+2*b*(a*v) := by
    have := dvd_mul_of_dvd_left hb (a*v)
    rw [mul_assoc]
    omega
  obtain ⟨t,ht,_⟩ := PairSumFibers.hensel_simple (p:=3) f (a*v)
    (by rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd]; exact g)
    (by rw [d,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]; exact p)
  exact ⟨t,sub_eq_zero.mp (by simpa [f] using ht)⟩

theorem Regular.paired (p : Regular n J r) : Paired n J r := by
  obtain ⟨a,b,c,u,d,ha,hb,hc,p,q,s,l,e,v,h⟩ := p
  obtain ⟨w,hw⟩ : (3:ℤ)^(d+1)∣3^J := pow_dvd_pow _ l
  rw [pow_succ] at hw
  obtain ⟨t,ht⟩ := solve_quadratic (unit_mul p q)
    (dvd_mul_of_dvd_right (dvd_mul_right (3:ℤ) w) (a+b)) v
  have pair : (3:ℤ)^r∣a-b := by rw [e]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ s) _
  refine ⟨a,b,c,ha,hb,hc,pair,t,?_⟩
  have base := congrArg (fun n : ℤ => (n:ℤ_[3])) h
  have dif := congrArg (fun n : ℤ => (n:ℤ_[3])) e
  have gap := congrArg (fun n : ℤ => (n:ℤ_[3])) hw
  push_cast at base dif gap ht
  rw [pow_succ _ (J+d),pow_add _ J d,gap,←ht] at base
  rw [max_eq_left (s.trans l.le),gap]
  linear_combination base-3*((3:ℤ_[3])^d*3*w)*t*(a+b)*dif

theorem Critical.paired (p : Critical n J r) : Paired n J r := by
  obtain ⟨a,c,v,d,ha,hc,p,l,e,g⟩ := p
  obtain ⟨t,ht,_⟩ := square_branch p g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨a,a,c,ha,ha,hc,by simp,3^k*t,?_⟩
  rw [e]
  push_cast
  rw [←ht,pow_succ _ (2*(max J r+k)),Nat.mul_comm 2 _,pow_mul,pow_add]
  ring

#print axioms Regular.paired
#print axioms Critical.paired
end ThreeCubesResearch.XS.Tri.Six

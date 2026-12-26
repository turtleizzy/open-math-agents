import Dec26NormParity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! A congruence obstruction at two from the quadratic factor of a
difference of cubes. It allows an arbitrary square scaling. -/
namespace ThreeCubesResearch.NormParity

theorem cubethree {c b a v g l : ℤ} (ac : 3∣a → 3∣c → False)
    (cb : IsCoprime c b) (v3 : ¬ 3∣v) (prim : 3∣g → 3∣l → False)
    (e : (v^2-a^3)*b^3*g^2=c^3*g^2+3*c*l^2) :
    IsCoprime (c+a*b) 3 := by
  have p : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hcb := cb.add_mul_right_left a
  apply IsCoprime.symm
  rw [p.coprime_iff_not_dvd]
  intro d
  have b3 : ¬ 3∣b := fun hb => p.not_isUnit (hcb.isUnit_of_dvd' d hb)
  have c3 : ¬ 3∣c := by
    intro hc
    have hab : 3∣a*b := by simpa using dvd_sub d hc
    exact ac ((p.dvd_or_dvd hab).resolve_right b3) hc
  have d3 : 3∣v^2*b^3*g^2 := by
    obtain ⟨t,ht⟩ := d
    refine ⟨t*(c^2-a*b*c+(a*b)^2)*g^2+c*l^2,?_⟩
    linear_combination e + (c^2-a*b*c+(a*b)^2)*g^2*ht
  have g3 : 3∣g := p.dvd_of_dvd_pow
      ((p.dvd_or_dvd d3).resolve_left (fun hd => (p.dvd_or_dvd hd).elim
        (fun hv => v3 (p.dvd_of_dvd_pow hv)) (fun hb => b3 (p.dvd_of_dvd_pow hb))))
  apply prim g3
  obtain ⟨t,ht⟩ := g3
  have h : 3∣c*l^2 := by
    refine ⟨((v^2-a^3)*b^3-c^3)*t^2,?_⟩
    rw [ht] at e
    apply mul_left_cancel₀ p.ne_zero
    linear_combination -e
  exact p.dvd_of_dvd_pow ((p.dvd_or_dvd h).resolve_left c3)

theorem mod4 {a v c b g l : ℤ}
    (ha : a%4=2 ∨ a%4=3) (hv : (v^2-a^3)%4=1) (ho : ¬ 2∣b*g)
    (e : (v^2-a^3)*b^3*g^2=c^3*g^2+3*c*l^2) :
    (3*c*b)%4=3 ∧ (c^2-a*b*c+(a*b)^2)%4=3 := by
  have cast {x y : ℤ} (h : x%4=y%4) : (x : ZMod 4) = y :=
    (ZMod.intCast_eq_intCast_iff _ _ 4).mpr h
  have castr {x : ℤ} (h : (x:ZMod 4)=3) : x%4=3 :=
    (ZMod.intCast_eq_intCast_iff x 3 4).mp (by simpa using h)
  have sq1 {x : ℤ} (h : ¬ 2∣x) : (x : ZMod 4)^2=1 := by
    rcases show x%4=1%4 ∨ x%4=3%4 by omega with r|r <;> rw [cast r] <;> decide
  have bc := sq1 (x:=b) (fun hb => ho (dvd_mul_of_dvd_left hb _))
  have gc := sq1 (x:=g) (fun hg => ho (dvd_mul_of_dvd_right hg _))
  have mm : (v:ZMod 4)^2-(a:ZMod 4)^3=1 := by
    have h := cast (x:=v^2-a^3) (y:=1) hv
    push_cast at h
    exact h
  have ac : (a:ZMod 4)=2 ∨ (a:ZMod 4)=3 :=
    ha.imp (fun h => by simpa using (cast (x:=a) (y:=2) h))
      (fun h => by simpa using (cast (x:=a) (y:=3) h))
  have ee := congrArg (fun i : ℤ => (i:ZMod 4)) e
  push_cast at ee
  rw [gc,mm] at ee
  have z : ∀ w x y t : ZMod 4, (w=2 ∨ w=3) → y^2=1 →
      1*y^3*1=x^3*1+3*x*t^2 → 3*x*y=3 ∧ x^2-w*y*x+(w*y)^2=3 := by
    decide
  have H := z _ _ _ _ ac bc ee
  constructor <;> apply castr <;> push_cast
  · exact H.1
  · exact H.2

theorem odd_mod4 {a v : ℤ} (ha : a%4=2) (hv : ¬2∣v) :
    (v^2-a^3)%4=1 := by
  have d : 2∣a := by omega
  obtain ⟨t,rfl⟩ := d
  obtain ⟨r,hr⟩ := Int.odd_iff.mpr (Int.two_dvd_ne_zero.mp hv)
  rw [hr, show (2*r+1)^2-(2*t)^3=1+4*(r^2+r-2*t^3) by ring]
  omega

theorem no_reduced_midpoint {c b a v g l : ℤ} (hc : 0<c) (hb : 0<b)
    (ac : IsCoprime c a) (cb : IsCoprime c b)
    (ha : a%4=2) (hv : ¬ 2∣v) (v3 : ¬ 3∣v) (ho : ¬ 2∣b*g)
    (prim : 3∣g → 3∣l → False)
    (e : (v^2-a^3)*b^3*g^2=c^3*g^2+3*c*l^2) : False := by
  have hk : 0 < 3*c*b := by positivity
  have hq : 0 < c^2-a*b*c+(a*b)^2 := by
    nlinarith [sq_nonneg (2*a*b-c), sq_pos_of_pos hc]
  obtain ⟨hk4,hq4⟩ := mod4 (Or.inl ha) (odd_mod4 ha hv) ho e
  have hr : IsCoprime (c+a*b) c := by
    simpa [add_comm] using (ac.mul_right cb).symm.add_mul_right_left 1
  have h3 : 3∣a → 3∣c → False := fun da dc => (show ¬IsUnit (3:ℤ) by decide) (ac.isUnit_of_dvd' dc da)
  have hrk := ((cubethree h3 cb v3 prim e).mul_right hr).mul_right (cb.add_mul_right_left a)
  have hg : g≠0 := fun h => ho (by simp [h])
  apply no_linked_norm (a:=a) (b:=b) (x:=v*b^2*g) (y:=l) hk hq hk4 hq4 hrk
    (ac.add_mul_left_left b) (dvd_mul_left _ _) (by ring) hg
  linear_combination b*e

end ThreeCubesResearch.NormParity

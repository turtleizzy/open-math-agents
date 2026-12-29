import Dec29AGITransfer
import Mathlib.RingTheory.Coprime.Basic

/-!
Arithmetic of the conics obtained from degree-six maps out of the
twice-punctured Fermat cubic. Geometry and elimination are in the
accompanying note and Python script.
-/

namespace ThreeCubesResearch.AGI.Circle

def N (X Y : ℤ) := X^2-X*Y+Y^2

def circle (a b e n X Y : ℤ) :=
  e*a*b*(a+b)*N X Y + b^3*(b*X-a*Y) -
    n*e^2*(a^2+b^2-e*(a-b)*X-e*b*Y)

def radius (a b e X Y : ℤ) :=
  (3*e*a*b*(a+b)*(X+Y)+3*(a^4+b^4))^2 +
  3*(3*e*a*b*(a+b)*(Y-X)-(a-b)^3*(a+b))^2 -
  12*(a^2-a*b+b^2)*(a^2+a*b+b^2)^3

theorem identity (a b e n X Y : ℤ) :
    radius a b e X Y = 36*a*b*(a+b)*(e*circle a b e n X Y +
      (e*((a-b)*X+b*Y)-(a^2+b^2))*(a^3+b^3-n*e^3)) := by
  unfold radius circle N
  ring

theorem circle_eq {a b e n X Y : ℤ} (seed : a^3+b^3=n*e^3)
    (h : radius a b e X Y=0) (hn : a*b*(a+b)*e ≠ 0) :
    circle a b e n X Y=0 := by
  have nz : 36*a*b*(a+b)*e ≠ 0 := by
    rw [show (36:ℤ)*a*b*(a+b)*e=36*(a*b*(a+b)*e) by ring]
    exact mul_ne_zero (by norm_num) hn
  apply mul_left_cancel₀ nz
  rw [identity,seed] at h
  linear_combination h

theorem denominator {a b e n X Y : ℤ}
    (seed : a^3+b^3=n*e^3) (cop : IsCoprime e b)
    (h : circle a b e n X Y=0) :
    e^2 ∣ b*X-a*Y ∧ e^2 ∣ X^3+Y^3 := by
  unfold circle at h
  have c2 : IsCoprime e (b^2) := by rw [pow_two]; exact cop.mul_right cop
  have c3 : IsCoprime e (b^3) := by rw [pow_succ]; exact c2.mul_right cop
  have c23 : IsCoprime (e^2) (b^3) := by rw [pow_two]; exact c3.mul_left c3
  have hd : e ∣ b*X-a*Y := by
    apply c3.dvd_of_dvd_mul_left
    refine ⟨n*e*(a^2+b^2-e*(a-b)*X-e*b*Y)-a*b*(a+b)*N X Y,?_⟩
    linear_combination h
  obtain ⟨u,hu⟩ := hd
  have norm : e ∣ (a+b)*N X Y := by
    apply c2.dvd_of_dvd_mul_left
    refine ⟨n*e^2*Y^2+u*(a+b)*(b*X+(a-b)*Y),?_⟩
    unfold N
    linear_combination Y^2*seed + (a+b)*(b*X+(a-b)*Y)*hu
  obtain ⟨v,hv⟩ := norm
  have hd2 : e^2 ∣ b*X-a*Y := by
    apply c23.dvd_of_dvd_mul_left
    refine ⟨n*(a^2+b^2-e*(a-b)*X-e*b*Y)-a*b*v,?_⟩
    linear_combination h - e*a*b*hv
  refine ⟨hd2,?_⟩
  obtain ⟨w,hw⟩ := hd2
  apply c23.dvd_of_dvd_mul_left
  refine ⟨n*e*Y^3+w*((b*X)^2+b*X*a*Y+(a*Y)^2),?_⟩
  linear_combination Y^3*seed + ((b*X)^2+b*X*a*Y+(a*Y)^2)*hw

theorem seed_three {a b e n : ℤ} (seed : a^3+b^3=n*e^3)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) : 3 ∣ e := by
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  by_contra bad
  have h : 3 ∣ a^3+b^3+(0:ℤ)^3 := by
    rw [seed,zero_pow (by decide : 3≠0),add_zero]
    exact dvd_mul_of_dvd_left h3 _
  have h' : ¬ 9 ∣ a^3+b^3+(0:ℤ)^3 := by
    rw [seed,zero_pow (by decide : 3≠0),add_zero]
    obtain ⟨m,rfl⟩ := h3
    rintro ⟨k,hk⟩
    rw [mul_assoc] at hk
    have hk' : 3 ∣ m*e^3 := ⟨k,by omega⟩
    rcases hp.dvd_or_dvd hk' with hm | he
    · omega
    · exact bad (hp.dvd_of_dvd_pow he)
  obtain ⟨hm,hs⟩ := ordinary_one h h'
  have hv := ordinary_two (show 3 ∣ a+b by omega) hm hs
  omega

theorem obstruction {a b e n X Y Z : ℤ}
    (seed : a^3+b^3=n*e^3) (cop : IsCoprime e b)
    (h : circle a b e n X Y=0) (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) :
    X^3+Y^3+Z^3 ≠ n := by
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hv : 9 ∣ X^3+Y^3 :=
    dvd_trans (show 9 ∣ e^2 from pow_dvd_pow_of_dvd (seed_three seed h3 h9) 2)
      (denominator seed cop h).2
  intro eq
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow (show 3 ∣ Z^3 by omega)
  have hz : 9 ∣ Z^3 := ⟨3*u^3,by rw [hu]; ring⟩
  omega

#print axioms identity
#print axioms circle_eq
#print axioms denominator
#print axioms seed_three
#print axioms obstruction

end ThreeCubesResearch.AGI.Circle

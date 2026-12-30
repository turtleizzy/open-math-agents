import Dec30NXAGapMoments

/-! A multiplicative character cannot take identical values on these translates. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

open Finset
variable {p h : ℕ} [hp : Fact p.Prime]

theorem small_unit (n : ℕ) (i : 0<n) (j : n<p) : (n:ZMod p)≠0 := by
  intro e
  exact j.not_ge (Nat.le_of_dvd i ((ZMod.natCast_eq_zero_iff _ _).mp e))

theorem distinct (i : 13<p) (j : p-1=2*h)
    (s : ∀ x : ZMod p, (-2*x^3+1)^h=(-2*x^3+9)^h) : False := by
  have u : (2:ZMod p)≠0 := by simpa using small_unit 2 (by decide) (by omega : 2<p)
  have coeff (k : ℕ) (b : 3*h < 3*k+(p-1)) (d : 3*k<p-1) :
      (9:ZMod p)^(h-k)=1 := by
    have l : k≤h := by omega
    have a := moment (p:=p) (k:=k) b d l 1
    simp_rw [s] at a
    rw [moment b d l,one_pow] at a
    have r := mul_right_cancel₀ (neg_ne_zero.mpr one_ne_zero) a
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr u))
      (mul_right_cancel₀ (choose_unit l (by omega)) r)
  let k := (p-1)/6+1
  have a := coeff k (by unfold k;omega) (by unfold k;omega)
  have b := coeff (k+1) (by unfold k;omega) (by unfold k;omega)
  rw [show h-k=h-(k+1)+1 by unfold k;omega,pow_succ,b,one_mul] at a
  have e : (8:ZMod p)=0 := by linear_combination a
  exact (show (8:ZMod p)≠0 by simpa using small_unit 8 (by decide) (by omega : 8<p)) e

theorem translated (i : 13<p) (j : p-1=2*h)
    (s : ∀ x : ZMod p, (-108*(-2*x^3+1)*(-2*x^3+9))^h=1) : False := by
  have c : (-108:ZMod p)^h=1 := by
    have d := s 0
    have z : (3:ZMod p)≠0 := by simpa using small_unit 3 (by decide) (by omega : 3<p)
    rw [show -108*(-2*(0:ZMod p)^3+1)*(-2*0^3+9)= -108*(3^2) by ring,
      mul_pow,←pow_mul,←j,ZMod.pow_card_sub_one_eq_one z,mul_one] at d
    exact d
  apply distinct i j
  intro x
  have e := s x
  rw [mul_pow,mul_pow,c,one_mul] at e
  have b : -2*x^3+1≠0 := by
    intro t
    rw [t,zero_pow (by omega : h≠0),zero_mul] at e
    exact zero_ne_one e
  have d : (-2*x^3+1)^h*(-2*x^3+1)^h=1 := by
    rw [←pow_add,←two_mul,←j,ZMod.pow_card_sub_one_eq_one b]
  exact mul_left_cancel₀ (pow_ne_zero h b) (d.trans e.symm)

#print axioms translated

end AGap

end ThreeCubesResearch.NX

import Dec26SexticAux
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

/-! A valuation test on the auxiliary cubic. It excludes a genuine
three-cubes point in each of its six orderings from this chart. -/

namespace ThreeCubesResearch.SexticCubic

variable {p : ℕ} [hp : Fact p.Prime]

def Anisotropic (p : ℕ) (a b c : ℤ) : Prop :=
  (a:ZMod p) ≠ 0 ∧ ∀ t : ZMod p, a*t^3+b*t+c ≠ 0

private theorem simultaneous {a b c X Y : ℤ} (ha : Anisotropic p a b c)
    (h : (p:ℤ) ∣ a*X^3+b*X*Y^2+c*Y^3) : (p:ℤ)∣X ∧ (p:ℤ)∣Y := by
  have eq : (a:ZMod p)*X^3+b*X*Y^2+c*Y^3=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  by_cases hy : (Y:ZMod p)=0
  · have hx : (X:ZMod p)=0 := by
      by_contra nx
      exact mul_ne_zero ha.1 (pow_ne_zero 3 nx) (by simpa [hy] using eq)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy⟩
  apply (ha.2 ((X:ZMod p)/Y) _).elim
  field_simp
  linear_combination eq

private theorem descend {a b c N : ℤ}
    (ha : Anisotropic p a b c) (hN : (p:ℤ)∣N) (h3 : ¬ (p:ℤ)^3∣N)
    (D : ℕ) (hd : 0<D) (X Y : ℤ)
    (h : a*X^3+b*X*Y^2+c*Y^3=N*(D:ℤ)^3) : False := by
  induction D using Nat.strong_induction_on generalizing X Y with
  | h D ih =>
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := simultaneous (X:=X) (Y:=Y) ha
      (by rw [h]; exact dvd_mul_of_dvd_left hN _)
    rw [hx,hy] at h
    have dv : (p:ℤ)^3∣N*(D:ℤ)^3 :=
      ⟨a*x^3+b*x*y^2+c*y^3,by linear_combination -h⟩
    have prime := Nat.prime_iff_prime_int.mp hp.out
    have dd : p∣D := by
      by_contra hn
      have np : ¬(p:ℤ)∣(D:ℤ) := fun hdv => hn (Int.ofNat_dvd.mp hdv)
      exact h3 ((prime.coprime_iff_not_dvd.mpr np).pow.dvd_of_dvd_mul_right dv)
    obtain ⟨d,he⟩ := dd
    have hd' : 0<d := Nat.pos_of_mul_pos_left (he ▸ hd : 0<p*d)
    have lt : d<D := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hd'
    refine ih d lt hd' x y ?_
    apply mul_left_cancel₀ (pow_ne_zero 3 prime.ne_zero)
    rw [he, Nat.cast_mul] at h
    linear_combination h

theorem valuation_block {n s z r : ℤ}
    (ha : Anisotropic p (3*s) (-3*z) r)
    (hN : (p:ℤ)∣-3*s*n) (h3 : ¬(p:ℤ)^3∣-3*s*n) :
    ¬ Aux n s z r := by
  rintro ⟨u,v,hh⟩
  let D := u.den*v.den
  let X := u.num*(v.den:ℤ)
  let Y := v.num*(u.den:ℤ)
  have ex : (X:ℚ)=u*D := by
    dsimp [X,D]
    push_cast
    rw [← mul_assoc,Rat.mul_den_eq_num]
  have ey : (Y:ℚ)=v*D := by
    dsimp [Y,D]
    push_cast
    rw [mul_comm (u.den:ℚ),← mul_assoc,Rat.mul_den_eq_num]
  refine descend ha hN h3 D (Nat.mul_pos u.den_pos v.den_pos) X Y ?_
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [ex,ey]
  linear_combination (D:ℚ)^3*hh

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem misses_34 :
    (3:ℤ)^3+2^3+(-1)^3=34 ∧
    ¬ Aux 34 (-5) (-1) 1 ∧ ¬ Aux 34 (-1) 3 3 ∧ ¬ Aux 34 (-2) 2 (-4) := by
  refine ⟨by decide,?_,?_,?_⟩
  · exact_mod_cast valuation_block (p:=17) (n:=34) (s:=-5) (z:=-1) (r:=1)
      (by unfold Anisotropic; decide +kernel) (by decide) (by decide)
  · exact_mod_cast valuation_block (p:=17) (n:=34) (s:=-1) (z:=3) (r:=3)
      (by unfold Anisotropic; decide +kernel) (by decide) (by decide)
  · exact_mod_cast valuation_block (p:=17) (n:=34) (s:=-2) (z:=2) (r:=-4)
      (by unfold Anisotropic; decide +kernel) (by decide) (by decide)

#print axioms valuation_block
#print axioms misses_34

end ThreeCubesResearch.SexticCubic

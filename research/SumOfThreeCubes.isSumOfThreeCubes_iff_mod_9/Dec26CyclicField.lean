import Dec26CyclicNorm
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Polynomial arithmetic in the rational field of the cube roots of unity. -/
namespace ThreeCubesResearch.CyclicField
open Polynomial

abbrev K := QuadraticAlgebra ℚ (-1) (-1)

instance noRoot : Fact (∀ r : ℚ, r^2 ≠ -1 + -1*r) :=
  ⟨fun r => by nlinarith [sq_nonneg (2*r+1)]⟩

def w : K := ⟨0,1⟩
def base : ℚ →+* K := algebraMap ℚ K
noncomputable def liftQ : ℚ[X] →+* K[X] := Polynomial.mapRingHom base
noncomputable def W : K[X] := C w
noncomputable def join (a b : ℚ[X]) : K[X] := liftQ a + W * liftQ b

theorem wmin : w^2+w+1=0 := by
  ext <;> norm_num [w,pow_two,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem Wmin : W^2+W+1=0 := by
  simpa only [W,map_add,map_pow,map_one,map_zero] using congrArg (C (R:=K)) wmin

theorem coeff_join (a b : ℚ[X]) (n : ℕ) :
    (join a b).coeff n = (⟨a.coeff n,b.coeff n⟩:K) := by
  change (a.map base+C w*b.map base).coeff n=_
  rw [coeff_add,coeff_C_mul,coeff_map,coeff_map]
  change (⟨a.coeff n,0⟩:K) + (⟨0,1⟩:K) * (⟨b.coeff n,0⟩:K) = _
  ext <;> simp

theorem eq_join (p : K[X]) : ∃ u v : ℚ[X], p=join u v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨u,v,hb⟩ := hq
    refine ⟨a+u,b+v,?_⟩
    rw [ha,hb]
    unfold join
    rw [map_add,map_add]; ring
  | monomial n z =>
    refine ⟨monomial n z.re,monomial n z.im,?_⟩
    apply Polynomial.ext
    intro i
    rw [coeff_join,coeff_monomial,coeff_monomial,coeff_monomial]
    split <;> rfl

theorem join_injective {a b u v : ℚ[X]} (h : join a b=join u v) : a=u ∧ b=v := by
  have he (i : ℕ) : (⟨a.coeff i,b.coeff i⟩:K) = ⟨u.coeff i,v.coeff i⟩ := by
    rw [← coeff_join,← coeff_join,h]
  exact ⟨Polynomial.ext fun i => congrArg QuadraticAlgebra.re (he i),
         Polynomial.ext fun i => congrArg QuadraticAlgebra.im (he i)⟩

theorem join_mul_left (c a b : ℚ[X]) :
    liftQ c * join a b = join (c*a) (c*b) := by
  simp only [join,map_mul]
  ring

theorem dvd_join {c a b : ℚ[X]} (h : liftQ c ∣ join a b) : c ∣ a ∧ c ∣ b := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨u,v,rfl⟩ := eq_join p
  rw [join_mul_left] at hp
  obtain ⟨ha,hb⟩ := join_injective hp
  exact ⟨⟨u,ha⟩,⟨v,hb⟩⟩

theorem join_mul (a b u v : ℚ[X]) :
    join a b * join u v = join (a*u-b*v) (a*v+b*u-b*v) := by
  simp only [join,map_sub,map_add,map_mul]
  linear_combination (liftQ b*liftQ v)*Wmin

def re3 {R : Type*} [CommRing R] (a b : R) : R := a^3-3*a*b^2+b^3
def im3 {R : Type*} [CommRing R] (a b : R) : R := 3*a^2*b-3*a*b^2

theorem join_cube (a b : ℚ[X]) : (join a b)^3=join (re3 a b) (im3 a b) := by
  rw [pow_succ,pow_two,join_mul,join_mul]
  unfold re3 im3
  congr 1 <;> ring

theorem W_mul_join (a b : ℚ[X]) : W * join a b=join (-b) (a-b) := by
  simp only [join,map_neg,map_sub]
  linear_combination liftQ b * Wmin

theorem diff_mul_join (a b : ℚ[X]) : (1-W)*join a b=join (a+b) (2*b-a) := by
  rw [sub_mul,one_mul,W_mul_join]
  simp only [join,map_neg,map_sub,map_add,map_mul,map_ofNat]
  ring

theorem norm_join (a b : ℚ[X]) :
    join a b * join (a-b) (-b) = liftQ (a^2-a*b+b^2) := by
  rw [join_mul,show a*(-b)+b*(a-b)-b*(-b) = 0 by ring,
    show a*(a-b)-b*(-b) = a^2-a*b+b^2 by ring]
  simp [join]

end ThreeCubesResearch.CyclicField

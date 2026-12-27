import Dec26GURecLocalGood

/-! Fix a reciprocal row. The residual integral curve asks for a
single square value on one progression of the first coordinate. -/
namespace ThreeCubesResearch.GURec
open PairSumFibers QuadraticIntegralPairFibers Polynomial

def form {A : Type*} [CommRing A] (s K R t y : A) :=
  s^2*t^3+3*K*s*t^2+3*K^2*t+3*y^2-3*s*y+s^2-R

theorem expansion {A : Type*} [CommRing A] (s K R t y : A) :
    (K+s*t)^3+y^3+(s-y)^3=K^3+s*R+s*form s K R t y := by unfold form;ring

variable {s K Q R L n t y : ℤ}

theorem Row.square (h : Row n s K Q R L) :
    form s K R t y=0 ↔
      3*(2*y-s)^2=K*L-12*K^2*t-12*K*s*t^2-4*s^2*t^3 := by
  unfold form
  constructor
  · intro hh
    linear_combination 4*hh+h.right
  · intro hh
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination hh-h.right

theorem Row.exact (h : Row n s K Q R L) (ne : s≠0) :
    (K+s*t)^3+y^3+(s-y)^3=n ↔ form s K R t y=0 := by
  rw [expansion s K R,h.sum,add_eq_left,mul_eq_zero]
  exact or_iff_right ne

theorem bad_local (c : IsCoprime s (3*K^2)) (R y : ℤ)
    {p : ℕ} [Fact p.Prime] (hz : (s:ZMod p)=0) :
    ∃ t : ℤ_[p], form (s:ℤ_[p]) K R t y=0 := by
  obtain ⟨a,b,e⟩ := c
  have h := congrArg (Int.castRingHom (ZMod p)) e
  simp only [map_add,map_mul,map_pow,map_one,Int.coe_castRingHom,hz,mul_zero,zero_add] at h
  have hn : ((3:ℤ):ZMod p)*(K:ZMod p)^2≠0 := by
    intro he
    rw [he,mul_zero] at h
    exact zero_ne_one h
  let B := 3*y^2-3*s*y+s^2-R
  let f : ℤ[X] := C (s^2)*X^3+C (3*K*s)*X^2+C (3*K^2)*X+C B
  have hh : ((f.eval (-B*b):ℤ):ZMod p)=0 := by
    simp only [f,eval_add,eval_mul,eval_X,eval_C,eval_pow]
    push_cast
    push_cast at h
    rw [hz]
    linear_combination -(B:ZMod p)*h
  have hu : ((f.derivative.eval (-B*b):ℤ):ZMod p)≠0 := by
    simp only [f,derivative_add,derivative_mul,derivative_C,derivative_X_pow,derivative_X,
      eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_one,eval_zero]
    simpa [hz] using hn
  obtain ⟨t,ht,_⟩ := hensel_simple f (-B*b) hh hu
  simp only [f,map_add,map_mul,map_pow,aeval_X,aeval_C,B] at ht
  simp only [algebraMap_int_eq,Int.coe_castRingHom] at ht
  push_cast at ht
  refine ⟨t,?_⟩
  unfold form
  linear_combination ht

theorem Row.everywhere (h : Row n s K Q R L) (h₄ : n%9≠4) (h₅ : n%9≠5)
    (hs : s ≡ pairSum n [ZMOD 3]) (p : ℕ) [hp : Fact p.Prime] :
    ∃ t y : ℤ_[p], form (s:ℤ_[p]) K R t y=0 := by
  by_cases hz : (s:ZMod p)=0
  · have co : IsCoprime s 3 := by
      apply IsCoprime.symm
      apply Int.prime_three.coprime_iff_not_dvd.mpr
      unfold Int.ModEq at hs
      rcases unit_sum n with h|h <;> omega
    obtain ⟨t,ht⟩ := bad_local (co.mul_right h.pair.pow_right) R 0 hz
    exact ⟨t,0,by simpa using ht⟩
  have co := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mpr hz)
  have u : IsUnit (s:ℤ_[p]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_intCast_eq_one_iff.mpr co.symm)
  obtain ⟨Y,Z,eq⟩ := local_unit h₄ h₅ hs p hz
  obtain ⟨t,he⟩ := (show (s:ℤ_[p]) ∣ Z-K from u.dvd)
  have hn : (n:ℤ_[p])=(K:ℤ_[p])^3+s*R := by exact_mod_cast h.sum
  refine ⟨t,Y,u.mul_left_cancel ?_⟩
  have ex := expansion (s:ℤ_[p]) K R t Y
  rw [show (K:ℤ_[p])+s*t=Z by linear_combination -he] at ex
  linear_combination eq-ex+hn

#print axioms Row.everywhere
end ThreeCubesResearch.GURec

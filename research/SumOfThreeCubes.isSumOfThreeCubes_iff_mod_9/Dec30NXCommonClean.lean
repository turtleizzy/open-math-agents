import Dec30NXCommonRegularCube
import SplitPrimeDouble

/-! Orienting all allowed prime factors consistently, including repetitions. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

def Allowed (n : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ p%3=1 ∧ IsCoprime n (p:ℤ) ∧ At p n

noncomputable def orient (p : ℕ) (q : p.Prime) (s : p%3=1) : Eis →+* ZMod p := by
  let : Fact p.Prime := ⟨q⟩
  exact Classical.choice (PrimeImage.split_reduction s)

def Clean (n : ℤ) (X : Eis) : Prop :=
  0<X.norm ∧ ∀ p : ℕ, ∀ q : p.Prime, (p:ℤ)∣X.norm →
    ∃ s : Allowed n p, orient p q s.2.1 X ≠ 0

variable {X Y : Eis} {p : ℕ} {n : ℤ}

theorem Allowed.gt (a : Allowed n p) : 4<p := by
  obtain ⟨q,t,_⟩ := a
  by_contra! h
  interval_cases p <;> norm_num at *

theorem Allowed.neg (a : Allowed n p) : Allowed (-n) p := by
  obtain ⟨q,s,c,x,t⟩ := a
  exact ⟨q,s,by rcases c with ⟨x,y,t⟩;exact ⟨-x,y,by simpa using t⟩,-x,by rw [show (-x)^3= -(x^3) by ring,t,Int.cast_neg]⟩

theorem Clean.good (a : Clean n X) (q : p.Prime) (s : p%3=1) : orient p q s X ≠ 0 := by
  let : Fact p.Prime := ⟨q⟩
  by_cases i : (p:ℤ)∣X.norm
  · obtain ⟨_,h⟩ := a.2 p q i
    exact h
  exact InertSymbol.nonzero _ i

theorem Clean.one (n : ℤ) : Clean n 1 := by
  refine ⟨by simp,fun p q e => ?_⟩
  exact ((Nat.prime_iff_prime_int.mp q).not_isUnit (isUnit_of_dvd_one (by simpa using e))).elim

theorem Clean.mul (a : Clean n X) (b : Clean n Y) : Clean n (X*Y) := by
  refine ⟨by rw [map_mul];exact mul_pos a.1 b.1,fun p q e => ?_⟩
  let : Fact p.Prime := ⟨q⟩
  rw [map_mul] at e
  have h : Allowed n p := by
    rcases (Nat.prime_iff_prime_int.mp q).dvd_or_dvd e with r|r
    · exact (a.2 p q r).choose
    exact (b.2 p q r).choose
  exact ⟨h,by rw [map_mul];exact mul_ne_zero (a.good _ _) (b.good _ _)⟩

theorem Clean.pow (a : Clean n X) (r : ℕ) : Clean n (X^r) := by
  induction r with
  | zero => rw [pow_zero]; exact one _
  | succ r h => rw [pow_succ]; exact h.mul a

theorem Clean.prod {ι : Type*} {U : ι → Eis} (s : Finset ι) (a : ∀ i, Clean n (U i)) :
    Clean n (∏ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | @insert i s t h => rw [Finset.prod_insert t]; exact (a i).mul h

#print axioms Allowed.neg
#print axioms Clean.prod

end Common

end ThreeCubesResearch.NX

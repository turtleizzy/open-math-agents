import Dec30NXCommonPrimitive

/-! Taking an oriented norm representative of every eligible positive integer. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {n : ℤ} {p d : ℕ}

def Eligible (n : ℤ) (d : ℕ) : Prop :=
  d≠0 ∧ ∀ p : ℕ, p.Prime → p∣d → Allowed n p

theorem Eligible.neg (e : Eligible n d) : Eligible (-n) d :=
  ⟨e.1,fun p q i => (e.2 p q i).neg⟩

theorem Allowed.eligible (a : Allowed n p) : Eligible n p := by
  refine ⟨a.1.ne_zero, fun q t i => ?_⟩
  rw [(Nat.prime_dvd_prime_iff_eq t a.1).mp i]
  exact a

theorem Allowed.factor (a : Allowed n p) :
    ∃ X : Eis, Clean n X ∧ X.norm=(p:ℤ) := by
  let : Fact p.Prime := ⟨a.1⟩
  obtain ⟨r,s,h⟩ := SplitPrimeDouble.oriented_norm a.1 a.2.1
  let W : Eis := ⟨3*r,-s⟩
  have e : W.norm=(p:ℤ) := by
    simp only [norm_formula,W]
    linear_combination -h
  let f := orient p a.1 a.2.1
  have b : ∃ X : Eis, X.norm=(p:ℤ) ∧ f X≠0 := by
    by_cases t : f W=0
    · refine ⟨star W,by rw [QuadraticAlgebra.norm_star,e],?_⟩
      intro l
      have u : W+star W=((2*W.re-W.im:ℤ):Eis) := by
        ext <;> simp <;> ring
      apply prime_trace a.gt e
      rw [←map_intCast f,←u,map_add,t,l,zero_add]
    exact ⟨W,e,t⟩
  obtain ⟨X,w,g⟩ := b
  refine ⟨X,⟨by rw [w];exact_mod_cast a.1.pos,fun q t i => ?_⟩,w⟩
  rw [w] at i
  have d : q∣p := by exact_mod_cast i
  have z := (Nat.prime_dvd_prime_iff_eq t a.1).mp d
  subst q
  exact ⟨a,g⟩

theorem eligible_factor (n : ℤ) : ∀ d : ℕ, Eligible n d →
    ∃ X : Eis, Clean n X ∧ X.norm=(d:ℤ) := by
  refine Nat.recOnMul ?_ ?_ ?_ ?_
  · exact fun i => (i.1 rfl).elim
  · exact fun _ => ⟨1,Clean.one n,by simp⟩
  · exact fun p q h => (h.2 _ q (dvd_refl _)).factor
  intro a b i j h
  obtain ⟨s,t⟩ := mul_ne_zero_iff.mp h.1
  obtain ⟨X,l,v⟩ := i ⟨s,fun p q d => h.2 p q (dvd_mul_of_dvd_left d _)⟩
  obtain ⟨Y,r,u⟩ := j ⟨t,fun p q d => h.2 p q (dvd_mul_of_dvd_right d _)⟩
  exact ⟨X*Y,l.mul r,by rw [map_mul,v,u,Nat.cast_mul]⟩

#print axioms Allowed.factor
#print axioms eligible_factor

end Common

end ThreeCubesResearch.NX

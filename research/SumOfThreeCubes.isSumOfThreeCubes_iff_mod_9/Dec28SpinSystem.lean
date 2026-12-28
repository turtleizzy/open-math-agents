import Dec28SpinRecover

/-! An equivalent integral problem with four Eisenstein variables and a bounded scale. Existence remains open. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra SumOfThreeCubes

def lowForm (n : ℤ) (L h u v : Eis) : ℤ :=
  n*h.norm - polar h L + polar u v

def highForm (n : ℤ) (L h u v : Eis) : ℤ :=
  polar (n*h-L) v + u.norm

def detForm (n : ℤ) (L h u v : Eis) : Eis :=
  (n:Eis)^2*h^3-3*n*L*h^2+3*L^2*h+u^3+n*v^3-3*(n*h-L)*u*v

structure System (n d : ℤ) (L h u v : Eis) : Prop where
  integral : (d:Eis) ∣ L
  low : lowForm n L h u v = 0
  high : highForm n L h u v = -2*d^2
  det : detForm n L h u v = (d:Eis)^3

def vec (n : ℤ) (L h u v : Eis) : Vec Eis := ⟨n*h-L,u,v⟩

theorem low_identity (n d : ℤ) (l h u v : Eis) :
    (R n (vec n (d*l) h u v)).r - d^2*l.norm = n*lowForm n (d*l) h u v := by
  simp [R,vec,lowForm,norm_formula,polar]
  ring

theorem det_identity (n d : ℤ) (l h u v : Eis) :
    N (n:Eis) (vec n (d*l) h u v) - (d:Eis)^3*(n-l^3) =
      n*(detForm n (d*l) h u v-(d:Eis)^3) := by
  simp only [N,vec,detForm]
  ring

theorem system_iff {n d : ℤ} (hn : n ≠ 0) (l h u v : Eis) :
    System n d (d*l) h u v ↔ Equations n d l (vec n (d*l) h u v) := by
  have hi : (n:Eis) ≠ 0 := by exact_mod_cast hn
  constructor
  · intro e
    refine ⟨sub_eq_zero.mp ?_,e.high,sub_eq_zero.mp ?_⟩
    · rw [low_identity,e.low,mul_zero]
    · rw [det_identity,e.det,sub_self,mul_zero]
  · intro e
    refine ⟨dvd_mul_right _ _,?_,e.high,?_⟩
    · apply (mul_eq_zero.mp _).resolve_left hn
      rw [← low_identity,e.low,sub_self]
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left hi
      rw [← det_identity,e.cubic,sub_self]

theorem System.sound {n d : ℤ} {L h u v : Eis}
    (e : System n d L h u v) (hn : n ≠ 0) (hd : d ≠ 0) :
    IsSumOfThreeCubes n := by
  obtain ⟨l,hl⟩ := e.integral
  subst L
  exact ((system_iff hn l h u v).mp e).sound hn hd

def Solved (n : ℤ) : Prop :=
  ∃ (d : ℤ) (L h u v : Eis), d ≠ 0 ∧ |d| ≤ 4*|n| ∧ System n d L h u v

theorem pointwise {n : ℤ} (hn : ¬ ∃ a : ℤ, a^3=n) :
    IsSumOfThreeCubes n ↔ Solved n := by
  have hn0 : n ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  constructor
  · rintro ⟨x,y,z,he⟩
    obtain ⟨d,B,hd,hb,eqs,⟨h,hh⟩,_⟩ := lift_triple hn he.symm
    refine ⟨d,_,h,B.s,B.t,hd,hb,(system_iff hn0 (w*ell x y z) h B.s B.t).mpr ?_⟩
    have hv : vec n (d*(w*ell x y z)) h B.s B.t = B :=
      Vec.ext (eq_sub_of_add_eq hh).symm rfl rfl
    rwa [hv]
  · rintro ⟨d,L,h,u,v,hd,_,e⟩
    exact e.sound hn0 hd

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → Solved n := by
  constructor
  · exact fun h n ha hn => (pointwise hn).mp ((h n).mpr ha)
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
    by_cases hc : ∃ a : ℤ, a^3=n
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨a,0,0,by simp⟩
    · exact (pointwise hc).mpr (h n ha hc)

#print axioms pointwise
#print axioms criterion

end ThreeCubesResearch.Spin

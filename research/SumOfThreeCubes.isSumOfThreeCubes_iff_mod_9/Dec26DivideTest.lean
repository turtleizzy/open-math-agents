import Dec26DivideExact
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A pointwise reduction of the original conjecture. The coefficient
m is unique once the third integer z is fixed. -/
namespace ThreeCubesResearch.NormDivision
open EisensteinResidual QuadraticAlgebra SumOfThreeCubes

def Hit (R m : ℤ) : Prop :=
  ∃ A L : Eis, R=m*A.norm ∧ L≠0 ∧ L.norm∣A.norm ∧
    (L.re-2*L.im)*A.re+(L.re+L.im)*A.im=m*L.norm^2

theorem Hit.sound {R m : ℤ} (h : Hit R m) :
    ∃ x y : ℤ, R=x^3+y^3 := by
  obtain ⟨A,L,ha,hl,hd,e⟩ := h
  obtain ⟨C,rfl,hs⟩ := divide hl hd ((scalar A L).trans e)
  refine ⟨C.re,C.im,?_⟩
  rw [← sum_cubes,hs,ha,map_mul]
  ring

theorem Core.test {R m : ℤ} (h : Core R m) (hr : R≠0) :
    (∃ x y : ℤ, R=x^3+y^3) ↔ Hit R m := by
  refine ⟨?_,Hit.sound⟩
  rintro ⟨x,y,he⟩
  let C : Eis := ⟨x,y⟩
  have eq : R=sum C*C.norm := he.trans (sum_cubes C).symm
  obtain ⟨L,hL⟩ := h.factor hr eq
  have ln : L≠0 := fun e => hr (by simp [eq,hL,e])
  have v := (divide_iff (m:=m) (A:=C*L) ln).mpr ⟨C,rfl,hL⟩
  exact ⟨C*L,L,by rw [eq,hL,map_mul];ring,ln,v.1,(scalar _ _).symm.trans v.2⟩

theorem residual {n z m : ℤ} (hn : z^3≠n) (h : Core (n-z^3) m) :
    (∃ x y : ℤ, n=x^3+y^3+z^3) ↔ Hit (n-z^3) m := by
  rw [←h.test (sub_ne_zero.mpr hn.symm)]
  simp only [sub_eq_iff_eq_add]

def HasHit (n : ℤ) : Prop :=
  ∃ z : ℤ, ∀ m : ℤ, Core (n-z^3) m → Hit (n-z^3) m

theorem pointwise {n : ℤ} (hn : ¬∃ a : ℤ, a^3=n) :
    IsSumOfThreeCubes n ↔ HasHit n := by
  constructor
  · rintro ⟨x,y,z,e⟩
    exact ⟨z,fun _ h => (residual (fun eq => hn ⟨z,eq⟩) h).mp ⟨x,y,e⟩⟩
  · rintro ⟨z,hz⟩
    have ne : z^3≠n := fun eq => hn ⟨z,eq⟩
    obtain ⟨m,h⟩ := reduce (sub_ne_zero.mpr ne.symm)
    obtain ⟨x,y,he⟩ := (residual ne h).mpr (hz m h)
    exact ⟨x,y,z,he⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → HasHit n := by
  constructor
  · exact fun h n ha hn => (pointwise hn).mp ((h n).mpr ha)
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
    by_cases hc : ∃ a : ℤ, a^3=n
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨a,0,0,by simp⟩
    · exact (pointwise hc).mpr (h n ha hc)

#print axioms Hit.sound
#print axioms residual
#print axioms criterion

end ThreeCubesResearch.NormDivision

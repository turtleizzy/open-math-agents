import Dec30NXSolidPositive

/-! An exact cube plus a fixed signed norm at all moduli, with unbounded third coordinate. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {n h m x y z : ℤ}

theorem zero_reach (i : m≠0) : Reach 0 1 m := by
  intro H
  obtain ⟨r,p,_,q⟩ := arbitrarily (m:=m) (n:=1) ⟨0,1,by ring⟩ i (by decide) 1 0 (max 1 H)
  refine ⟨⟨r^3,0⟩,-r^2,?_,?_,?_⟩
  · simpa [mark] using p.pow 3
  · simp [norm_formula]
    ring
  have a : H<r^2 := by nlinarith [show H<r by omega,show 1<r by omega]
  simpa [abs_neg,abs_of_nonneg (sq_nonneg r)] using a

theorem positive_reach (h : Positive n) (i : m≠0) : Reach n 1 m := by
  by_cases e : n=0
  · subst n
    exact zero_reach i
  exact (positive h).reach e i

theorem neg_reach (s : Reach (-n) 1 m) : Reach n (-1) m := by
  intro H
  obtain ⟨X,z,b,e,f⟩ := s H
  refine ⟨-X,-z,?_,?_,by simpa using f⟩
  · simpa [mark,neg_add,add_comm] using b.neg
  rw [norm_formula] at e ⊢
  simp only [re_neg,im_neg]
  linear_combination -e

theorem sign_choice (h : n%9≠4 ∧ n%9≠5) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ∀ m : ℤ, m≠0 → Reach n s m := by
  by_cases e : Positive n
  · exact ⟨1,.inl rfl,fun _ => positive_reach e⟩
  have j : Positive (-n) := by unfold Positive at *;omega
  exact ⟨-1,.inr rfl,fun _ i => neg_reach (positive_reach j i)⟩

theorem residue_obstruction (p : h ≡ x+y [ZMOD 9]) (e : z^3+h*(x^2-x*y+y^2)=n) :
    n%9≠4 ∧ n%9≠5 := by
  have k : n ≡ z^3+x^3+y^3 [ZMOD 9] := by
    rw [←e,add_assoc,show x^3+y^3=(x+y)*(x^2-x*y+y^2) by ring]
    exact (p.mul_right _).add_left _
  have a := DyadicNorm.cubic x
  have b := DyadicNorm.cubic y
  have c := DyadicNorm.cubic z
  unfold Int.ModEq at k
  omega

theorem criterion (n : ℤ) :
    (n%9≠4 ∧ n%9≠5) ↔
    ∃ h : ℤ, (h=1 ∨ h= -1) ∧ ∀ m : ℤ, m≠0 → ∀ H : ℤ,
      ∃ x y z : ℤ, n=z^3+h*(x^2-x*y+y^2) ∧ m∣x+y-h ∧ H < |z| := by
  constructor
  · intro i
    obtain ⟨h,w,e⟩ := sign_choice i
    refine ⟨h,w,?_⟩
    intro m k H
    obtain ⟨X,z,j,b,t⟩ := e m k H
    exact ⟨X.re,X.im,z,by rw [←norm_formula,b],j.dvd,t⟩
  rintro ⟨h,_,u⟩
  obtain ⟨x,y,z,e,v,_⟩ := u 9 (by decide) 0
  exact residue_obstruction (Int.modEq_iff_dvd.mpr v) e.symm

#check criterion
#print axioms positive_reach
#print axioms criterion

end Solid

end ThreeCubesResearch.NX

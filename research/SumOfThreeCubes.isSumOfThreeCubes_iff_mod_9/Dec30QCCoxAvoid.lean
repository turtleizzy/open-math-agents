import Dec30QCCoxBound

/-! An avoiding column with an explicit polynomial bound on its twist. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary
open ThreeCubesResearch.QC.Flag Flag.Solid

variable {n m x y z : ℤ}

theorem avoid (hn : ¬∃ i : ℤ, i^3=n) (he : x^3+y^3+z^3=n)
    (h : Primitive x y z) (hs : ¬3 ∣ y+z) (hm : 0 < m) (hm₃ : 3 ∣ m) :
    ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis), q.norm ≤ bound n m ∧ IsCoprime m q.norm ∧
      Lift n q A B (beta y z) x ∧ beta y z ∣ ev (x:Eis) B := by
  have hz : n ≠ 0 := fun w => hn ⟨0,by simp [w]⟩
  have hb := (away hn he).2
  have eq : (beta y z).re^3+(beta y z).im^3+x^3=n := by
    change y^3+z^3+x^3=n
    linear_combination he
  obtain ⟨q₀,_,P,_,_,H,hq,_,_,_,_,_,_,_,hp⟩ := short_lift hn eq
  have hd := EisensteinResidual.norm_pos H.nonzero
  obtain ⟨B,q₁,h₁,h₂,h₃,h₄⟩ := start h he hs 1 hm.ne' hm₃
  have hx : beta y z ∣ (n:Eis)-(x:Eis)^3 :=
    ⟨((y+z:ℤ):Eis)*star (beta y z),by linear_combination -base he⟩
  obtain ⟨U,hU⟩ := index hb hx hp h₂ H.col
  obtain ⟨V,hV⟩ := reduce U (mul_pos hd hm)
  obtain ⟨q,_,div,eqn,hg⟩ := family_data V 0 hx hp h₂ h₃ h₁ hm₃ h₄
  have eq' := norm_line hb hd rfl H.col hU eqn
  rw [Form.norm_value,mul_zero] at eq'
  have t (S : Vec Eis) : Flag.Solid.translate S 0=S := by simp [Flag.Solid.translate]
  rw [t] at eq'
  have nq : q ≠ 0 := by
    rintro rfl
    exact hg 3 (by decide) hm₃ (by simp)
  have nz : ∀ J : Vec Eis, N (n:Eis) J=q*beta y z → J.r ≠ 0 ∨ J.s ≠ 0 ∨ J.t ≠ 0 := by
    intro J e
    by_contra! bad
    exact (mul_ne_zero nq hb) (by rw [←e]; simp [N,bad])
  obtain ⟨q',A,lift',_⟩ := lift_grid hn hb eq (nz _ eqn) div
  have r : q'=q := mul_right_cancel₀ hb (lift'.col.symm.trans eqn)
  subst q'
  exact ⟨q,A,_,bounded hz hm hd hq hV eq',hg.coprime,lift',div⟩

#print axioms avoid

end Cox

end ThreeCubesResearch.QC

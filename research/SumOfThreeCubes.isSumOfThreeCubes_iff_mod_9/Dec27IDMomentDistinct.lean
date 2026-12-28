import Dec27IDMomentFormula
import Dec26TripleReciprocity

/-! Repeating one slope forces a fourth-power divisor at hard levels,
even with arbitrary rational shifts and scale. -/
namespace ThreeCubesResearch.ID.Translate
open TripleReciprocity Moment

variable {A B C X Y Z r d : ℚ} {n z : ℤ}

theorem RationalJet.coincident (h : RationalJet n ((1+r)*X) ((1+r)*Y) C
    (3*X) (3*Y) (3*Z) d)
    (hn : Hard n) (hz : ¬3∣z) (he : (z:ℚ)=3*Z+d*C) (hd : d≠1) :
    ¬Free n := by
  unfold Hard at hn
  have hn' : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hg : X^3+Y^3+Z^3≠0 := by
    intro hg
    apply mul_ne_zero hn' (sub_ne_zero.mpr (Ne.symm hd))
    linear_combination -h.base+27*hg
  obtain ⟨hr,hf⟩ := formula (A:=X^3+Y^3) (B:=Z) (C:=C-Z) (r:=r) (d:=d)
    (z:=z) hg hn' rfl
    (by linear_combination (h.first-h.base)/27)
    (by linear_combination (3*h.second-2*h.first-h.base)/27)
    (by linear_combination h.source) (by linear_combination h.base) (by linear_combination he)
  exact Moment.hard (by omega) (by omega) hz hr hf

theorem RationalJet.distinct (h : RationalJet n A B C X Y Z d)
    {x y : ℤ} (hn : Hard n) (hfree : Free n)
    (hx : (x:ℚ)=X+d*A) (hy : (y:ℚ)=Y+d*B) (hz : (z:ℚ)=Z+d*C) (hd : d≠1) :
    X*B≠Y*A := by
  have he : x^3+y^3+z^3=n := by
    have hq : (x:ℚ)^3+(y:ℚ)^3+(z:ℚ)^3=n := by
      rw [hx,hy,hz]
      exact h.polar.1
    exact_mod_cast hq
  have hZ := (hard_residues hn he).2.2.2
  have hn' : (n:ℚ)≠0 := by unfold Hard at hn;exact_mod_cast (show n≠0 by omega)
  intro hab
  have he' : ∃ r : ℚ, A=(1+r)*(X/3) ∧ B=(1+r)*(Y/3) := by
    by_cases hX : X=0
    · by_cases hY : Y=0
      · have h₀ : Z^3=(n:ℚ)*(1-d) := by simpa [hX,hY] using h.base
        have hp : Z≠0 := by
          intro hZ'
          apply mul_ne_zero hn' (sub_ne_zero.mpr (Ne.symm hd))
          simpa [hZ'] using h₀.symm
        have h₁ : 3*(Z^2*C)=(n:ℚ)*(1-d) := by simpa [hX,hY] using h.first
        have h₂ : 3*(Z*C^2)=(n:ℚ)*(1-d) := by simpa [hX,hY] using h.second
        have h₃ : 3*C=Z := by
          apply mul_left_cancel₀ (pow_ne_zero 2 hp)
          linear_combination h₁-h₀
        exfalso
        apply mul_ne_zero hn' (sub_ne_zero.mpr (Ne.symm hd))
        linear_combination (h₀-3*h₂+Z*(3*C+Z)*h₃)/2
      exact ⟨3*B/Y-1,by field_simp;linear_combination -3*hab,by field_simp;ring⟩
    exact ⟨3*A/X-1,by field_simp;ring,by field_simp;linear_combination 3*hab⟩
  obtain ⟨r,hr,hs⟩ := he'
  have hj : RationalJet n ((1+r)*(X/3)) ((1+r)*(Y/3)) C
      (3*(X/3)) (3*(Y/3)) (3*(Z/3)) d := by
    rw [←hr,←hs,show 3*(X/3)=X by ring,show 3*(Y/3)=Y by ring,show 3*(Z/3)=Z by ring]
    exact h
  exact hj.coincident hn hZ (by linear_combination hz) hd hfree

#print axioms RationalJet.coincident
#print axioms RationalJet.distinct

end ThreeCubesResearch.ID.Translate

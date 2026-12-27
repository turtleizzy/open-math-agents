import Dec26GUFlexSquareNorm

/-! Removing common factors of the two coefficients of the linear
equation. The common factor cubed divides the represented level. -/
namespace ThreeCubesResearch.GUFlex

variable {s x D A d b X Y R e n q : ℤ}

def LevelReduced (n : ℤ) : Prop :=
  ∀ e : ℤ, IsCoprime e 3 → e^3∣n → IsUnit e

theorem Seed.basic (p : Seed A d b X Y) :
    IsCoprime (X-Y) b ∧ IsCoprime (2*X+Y) b ∧ IsCoprime 3 b := by
  apply gap_cp (M:=b*A^2) (by linear_combination p.gap) p.xb
  exact fun h => dvd_mul_of_dvd_left h _

theorem Hit.content (p : Hit s x D A d b X Y R)
    (hB : e∣2*X+Y) (hd : e∣d) (level : n=x^3+s*q) :
    IsCoprime e 3 ∧ e^3∣n := by
  have ae := p.ad.of_isCoprime_of_dvd_right hd
  have eb := p.basic.2.1.of_isCoprime_of_dvd_left hB
  have c : IsCoprime e (b^2*A^2) := eb.pow_right.mul_right ae.symm.pow_right
  obtain ⟨k,hk⟩ := hB
  have c3 : IsCoprime e (3*X^2) := by
    rw [show 3*X^2=b^2*A^2+e*(k*(X-Y)) by
      linear_combination p.gap+(X-Y)*hk]
    exact c.add_mul_left_right _
  have ex : IsCoprime e X := c3.of_isCoprime_of_dvd_right ⟨3*X,by ring⟩
  obtain ⟨m,hm⟩ := hd
  have er : e∣R := by
    apply (show IsCoprime e (A^2) from ae.symm.pow_right).dvd_of_dvd_mul_right
    exact ⟨-b*m*D-k*x,by linear_combination p.line-b*D*hm-x*hk⟩
  obtain ⟨r,hr⟩ := er
  have es : e^3∣s := by
    apply (show IsCoprime (e^3) X from ex.pow_left).dvd_of_dvd_mul_right
    exact ⟨m^2*r,by linear_combination p.multiple+(d+e*m)*R*hm+(e*m)^2*hr⟩
  have dx : e∣x := by
    apply ae.symm.dvd_of_dvd_mul_right
    exact ⟨m*D,by linear_combination D*hm-p.ratio⟩
  exact ⟨c3.of_mul_right_left,level.symm ▸ dvd_add (pow_dvd_pow_of_dvd dx 3)
    (dvd_mul_of_dvd_left es q)⟩

theorem Hit.cp (p : Hit s x D A d b X Y R)
    (level : n=x^3+s*q) (red : LevelReduced n) :
    IsCoprime (2*X+Y) (b*d) := by
  apply p.basic.2.1.mul_right
  obtain ⟨e,u,v,c,hB,hd⟩ := Dec26GU.normalize (2*X+Y) d
  obtain ⟨ct,dv⟩ := p.content ⟨u,hB⟩ ⟨v,hd⟩ level
  rw [hB,hd]
  rcases Int.isUnit_iff.mp (red e ct dv) with rfl|rfl
  · simpa using c
  · simpa only [neg_one_mul] using c.neg_left.neg_right

#print axioms Hit.content
#print axioms Hit.cp

end ThreeCubesResearch.GUFlex

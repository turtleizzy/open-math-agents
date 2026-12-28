import Dec28SADisplace

/-! Every prescribed return error occurs modulo every power of a shifted divisor. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d b c T : ℤ} {U : Vec ℤ} {M V : Eis}

variable (p : Params n k C D U)

theorem digit (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r)
    (cg : IsCoprime c p.G) (he : T ≡ d-ell (M*V) [ZMOD c]) :
    ∃ x Y' d' : ℤ, ∃ V' : Eis, Row n C D (r+p.move M (c*x)) Y' d' M V' U ∧
      T ≡ d'-ell (M*V') [ZMOD b*c] := by
  obtain ⟨e,ee⟩ := he.dvd
  obtain ⟨x,hx⟩ := solve_residue (p.deriv_unit w hb cp) (-p.G*e)
  obtain ⟨Y',d',V',w',h,_⟩ := p.displace w hb cp (c*x)
  refine ⟨x,Y',d',V',w',?_⟩
  apply cancel_mod ((p.v_G.of_isCoprime_of_dvd_left hb).mul_left cg)
  have hd : b*c ∣ b*(c*x) := by rw [← mul_assoc]; exact dvd_mul_right ..
  apply Int.ModEq.trans _ (h.of_dvd hd)
  obtain ⟨a,ha⟩ := hx.dvd
  exact Int.modEq_iff_dvd.mpr ⟨a,by linear_combination p.G*ee + c*ha⟩

theorem powers (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r)
    (T : ℤ) (m : ℕ) :
    ∃ x Y' d' : ℤ, ∃ V' : Eis, Row n C D (r+p.move M x) Y' d' M V' U ∧
      T ≡ d'-ell (M*V') [ZMOD b^m] := by
  induction m with
  | zero =>
    exact ⟨0,Y,d,V,by simpa [move,step] using w,by simp [Int.modEq_iff_dvd]⟩
  | succ m ih =>
    obtain ⟨x,Y',d',V',w',he⟩ := ih
    have cr := cop_mod cp (p.move_mod hb r M x)
    obtain ⟨y,Y'',d'',V'',w'',he'⟩ := p.digit w' hb cr
      ((p.v_G.of_isCoprime_of_dvd_left hb).pow_left (m:=m)) he
    refine ⟨x+b^m*y,Y'',d'',V'',?_,?_⟩
    · rw [p.move_add,← add_assoc]
      exact w''
    rw [pow_succ']
    exact he'

theorem power_progression (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r)
    (T : ℤ) (m : ℕ) :
    ∃ x : ℤ, ∀ i : ℤ, ∃ Y' d' : ℤ, ∃ V' : Eis,
      Row n C D (r+p.move M (x+b^m*i)) Y' d' M V' U ∧ T ≡ d'-ell (M*V') [ZMOD b^m] := by
  obtain ⟨x,Y',d',V',w',he⟩ := p.powers w hb cp T m
  refine ⟨x,?_⟩
  intro i
  have cr := cop_mod cp (p.move_mod hb r M x)
  obtain ⟨Y'',d'',V'',w'',he',_⟩ := p.displace w' hb cr (b^m*i)
  refine ⟨Y'',d'',V'',?_,he.trans ?_⟩
  · rw [p.move_add,← add_assoc]
    exact w''
  apply cancel_mod ((p.v_G.of_isCoprime_of_dvd_left hb).pow_left (m:=m))
  have hi : b^m ∣ b^m*i := dvd_mul_right ..
  apply Int.ModEq.trans _ (he'.of_dvd (dvd_mul_of_dvd_right hi _))
  rw [Int.modEq_iff_dvd,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right hi _

/-- Arbitrary precision at a shifted factor, still short of equality in the integers. -/
theorem local_return (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r)
    (m : ℕ) :
    ∃ x : ℤ, ∀ i : ℤ, ∃ Y' d' : ℤ, ∃ V' : Eis,
      Row n C D (r+p.move M (x+b^m*i)) Y' d' M V' U ∧ d' ≡ ell (M*V') [ZMOD b^m] := by
  obtain ⟨x,hx⟩ := p.power_progression w hb cp 0 m
  refine ⟨x,?_⟩
  intro i
  obtain ⟨Y',d',V',w',he⟩ := hx i
  exact ⟨Y',d',V',w',Int.ModEq.symm (Int.modEq_iff_dvd.mpr (he.dvd_iff.mp (dvd_zero _)))⟩

#print axioms digit
#print axioms powers
#print axioms power_progression
#print axioms local_return

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

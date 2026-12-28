import Dec28SAPowers

/-! Exact correspondence between inner-parameter digits and return-error digits. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d Y' d' b x y T : ℤ} {U : Vec ℤ} {M V V' : Eis}
variable (p : Params n k C D U)

include p in
theorem row_unique (w : Row n C D r Y d M V U) (w' : Row n C D r Y' d' M V' U) :
    Y=Y' ∧ d=d' ∧ V=V' := by
  have ha := p.seed.data.anonzero
  have hd := p.seed.data.dpos.ne'
  have hy := mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero 2 ha)) (w.base.symm.trans w'.base)
  have hv := mul_left_cancel₀ (pow_ne_zero 2 (show (A n C D:Eis) ≠ 0 by exact_mod_cast ha))
    (w.pair.symm.trans w'.pair)
  have he : Y^3-n ≠ 0 := by
    intro h
    exact p.seed.chart.unit_three w (h.symm ▸ dvd_zero _)
  rw [w.eq] at he
  have h := w'.eq
  rw [← hy,← hv,w.eq] at h
  exact ⟨hy,mul_right_cancel₀ (right_ne_zero_of_mul he) h,hv⟩

theorem isometry (hb : b ∣ p.v) (cp : IsCoprime b r) (m : ℕ)
    (w : Row n C D (r+p.move M x) Y d M V U)
    (w' : Row n C D (r+p.move M y) Y' d' M V' U) :
    (x ≡ y [ZMOD b^m]) ↔ d-ell (M*V) ≡ d'-ell (M*V') [ZMOD b^m] := by
  have cr := cop_mod cp (p.move_mod hb r M x)
  have ca := p.deriv_unit w hb cr
  obtain ⟨Y₀,d₀,V₀,w₀,e,_⟩ := p.displace w hb cr (y-x)
  rw [add_assoc,← p.move_add,add_sub_cancel] at w₀
  obtain ⟨_,hd,hv⟩ := p.row_unique w₀ w'
  rw [hd,hv] at e
  obtain ⟨a,ha⟩ := e.dvd
  let B := p.deriv M (r+p.move M x)+b*a
  have cb : IsCoprime b B := cop_mod ca (Int.modEq_iff_dvd.mpr ⟨a,by unfold B; ring⟩)
  have h : p.G*((d'-ell (M*V'))-(d-ell (M*V))) = B*(y-x) := by
    unfold B
    linear_combination ha
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  constructor
  · intro hi
    apply ((p.v_G.of_isCoprime_of_dvd_left hb).pow_left (m:=m)).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_of_dvd_right hi _
  intro he
  apply (cb.pow_left (m:=m)).dvd_of_dvd_mul_left
  rw [← h]
  exact dvd_mul_of_dvd_right he _

/-- Each error target specifies exactly one residue class of the inner step. -/
theorem local_class (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r)
    (T : ℤ) (m : ℕ) :
    ∃ x : ℤ, ∀ y : ℤ, ∃ Y' d' : ℤ, ∃ V' : Eis,
      Row n C D (r+p.move M y) Y' d' M V' U ∧
      (T ≡ d'-ell (M*V') [ZMOD b^m] ↔ x ≡ y [ZMOD b^m]) := by
  obtain ⟨x,Y₀,d₀,V₀,w₀,e⟩ := p.powers w hb cp T m
  refine ⟨x,?_⟩
  intro y
  obtain ⟨Y',d',V',w',_⟩ := p.displace w hb cp y
  refine ⟨Y',d',V',w',?_⟩
  rw [p.isometry hb cp m w₀ w']
  exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩

#print axioms row_unique
#print axioms isometry
#print axioms local_class

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

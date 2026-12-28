import Dec28SALift

/-! Prescribe any point on the selected line while preserving the integral multiplier. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r r' j j' z t b h Y d E I : ℤ} {U : Vec ℤ} {M V : Eis}

theorem mass_congr (hr : r ≡ r' [ZMOD b]) (hj : j ≡ j' [ZMOD b]) (n C D : ℤ) :
    massForm n C D r j ≡ massForm n C D r' j' [ZMOD b] := by
  have he := (hj.mul_left (C^2)).sub hr
  exact ((((he.pow 2).sub (hr.mul he)).add (hr.pow 2)).mul_left (3*C^2)).add_left (W n C D)

namespace Params

variable (p : Params n k C D U)

theorem row_step (hb : b ∣ p.v) (hr : b ∣ C+r^2)
    (hj : p.first r j) (hz : p.second r j z) (ht : p.third r j t)
    (hD : D ∣ C+3*r^2) (hm : D^3*M.norm ∣ massForm n C D r j) (hh : D^3*M.norm ∣ h) :
    ∃ Y' d' E' I' : ℤ, Row n C D (r+p.step h) Y' d' M (J E' I') U ∧
      p.J₀*j-t-54*C^4*h ≡ I' [ZMOD b] ∧ b ∣ p.G*E'+9*k*(r+p.step h)*I' := by
  have hj' := p.jump_step hj h
  obtain ⟨z',hz'⟩ := p.z_step hz h (p.jump r h)
  obtain ⟨t',ht',hi⟩ := p.target_step hb hr ht h
  have e : r ≡ r+p.step h [ZMOD D^3*M.norm] := Int.modEq_iff_dvd.mpr
    (by rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_right hh _)
  have f : j ≡ j+p.v*p.jump r h [ZMOD D^3*M.norm] := by
    rw [Int.modEq_iff_dvd,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _) _
  have hd := e.of_dvd (show D ∣ D^3*M.norm from
    dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3≠0)) _)
  have hD' := (((hd.pow 2).mul_left 3).add_left C).dvd_iff.mp hD
  have hr' := (((p.step_mod hb r h).pow 2).add_left C).dvd_iff.mp hr
  have dv : A n C D ∣ (r+p.step h)*B n C D (r+p.step h) := ⟨_,p.tilt_eq hj'⟩
  obtain ⟨Y',hy'⟩ := base_select p.seed.data hD' dv
  obtain ⟨d',hm'⟩ := (mass_congr e f n C D).dvd_iff.mp hm
  refine ⟨Y',d',_,_,?_,hi,p.line_relation hb hr' hj' hz' ht'⟩
  apply row_of_equations p.seed.data hy' _ (p.pair_eq hj' hz' ht')
  rw [p.mass_eq hj',hm']
  ring

theorem line_unique (hb : b ∣ p.v) (hr : r ≡ r' [ZMOD b]) {E' I' : ℤ}
    (hi : I ≡ I' [ZMOD b]) (he : b ∣ p.G*E+9*k*r*I)
    (he' : b ∣ p.G*E'+9*k*r'*I') : E ≡ E' [ZMOD b] := by
  have hf := ((hr.mul_left (9*k)).mul hi).add_left (p.G*E)
  apply cancel_mod (p.v_G.of_isCoprime_of_dvd_left hb)
  rw [Int.modEq_iff_dvd,show p.G*E'-p.G*E =
      (p.G*E'+9*k*r'*I')-(p.G*E+9*k*r'*I') by ring]
  exact dvd_sub he' (hf.dvd_iff.mp he)

theorem steer (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r)
    (he : b ∣ p.G*E+9*k*r*I) :
    ∃ x : ℤ, ∀ i : ℤ, ∃ Y' d' E' I' : ℤ,
      Row n C D (r+p.step (D^3*M.norm*(x+b*i))) Y' d' M (J E' I') U ∧
      E ≡ E' [ZMOD b] ∧ I ≡ I' [ZMOD b] := by
  obtain ⟨j,z,t,hj,hz,ht,_,hd,_⟩ := p.coords_iff.mp w
  obtain ⟨hD,_,hv,_⟩ := p.local_iff.mp ⟨Y,d,M,V,w⟩
  have hr := cp.dvd_of_dvd_mul_left (dvd_trans hb hv)
  have hm : D^3*M.norm ∣ massForm n C D r j := ⟨d,by rw [hd]; ring⟩
  have h₅₄ : IsCoprime p.v 54 := by
    simpa using p.v_two.mul_right (p.v_three.pow_right (n:=3))
  have h₁ := (h₅₄.mul_right (p.v_C.pow_right (n:=4))).of_isCoprime_of_dvd_left hb
  have h₂ := (p.shift_row w hb cp).2.1.of_mul_right_left
  obtain ⟨x,hx⟩ := solve_residue (h₁.mul_right h₂) (p.J₀*j-t-I)
  refine ⟨x,?_⟩
  intro i
  let a := D^3*M.norm*(x+b*i)
  obtain ⟨Y',d',E',I',w',hi,he'⟩ := p.row_step hb hr hj hz ht hD hm
    (show D^3*M.norm ∣ a from dvd_mul_right ..)
  have e : I ≡ p.J₀*j-t-54*C^4*a [ZMOD b] := by
    have f := hx.dvd
    rw [Int.modEq_iff_dvd,show p.J₀*j-t-54*C^4*a-I =
        -(54*C^4*(D^3*M.norm)*x-(p.J₀*j-t-I))-b*(54*C^4*D^3*M.norm*i) by
      unfold a; ring]
    exact dvd_sub (dvd_neg.mpr f) (dvd_mul_right ..)
  exact ⟨Y',d',E',I',w',p.line_unique hb (p.step_mod hb r a) (e.trans hi) he he',e.trans hi⟩

#print axioms mass_congr
#print axioms row_step
#print axioms line_unique
#print axioms steer

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra

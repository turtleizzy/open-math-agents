import Dec28SAChoice
import Dec28SAMixedCRT

/-! Realizing every denominator allowed by the coprime decomposition. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r j a b c d : ℤ} {U : Vec ℤ}

namespace Params

variable {p : Params n k C D U}

theorem Choice.residue (S : p.Choice a b c d) :
    ∃ t : ℤ, ∀ r : ℤ, t ≡ r [ZMOD D*(p.u₀*p.v^2)] → p.Fits a b c d r := by
  obtain ⟨x,hx⟩ := (p.parts.branch p.seed).root
  have d₁ : a ∣ p.u := dvd_trans (show a ∣ p.u₀ from ⟨b,S.first⟩) p.u₀_dvd
  obtain ⟨u,hu,hu'⟩ := NormLift.crt S.cop₁ x 0
  obtain ⟨y,hy⟩ := (p.lift_iff (show c ∣ p.v from ⟨d,S.second⟩)).mpr S.split
  obtain ⟨v,hv,hv'⟩ := NormLift.crt ((S.cop₂.pow_left (m:=2)).pow_right (n:=2)) y 0
  obtain ⟨w,hw,hw'⟩ := NormLift.crt (p.u₀_v.pow_right (n:=2)) u v
  obtain ⟨z,hz⟩ := p.seed.data.root
  have hc := p.seed.data.coprime_A
  rw [p.prod_eq] at hc
  have cp := (hc.of_mul_right_left.of_isCoprime_of_dvd_right p.u₀_dvd).mul_right
    (hc.of_mul_right_right.pow_right (n:=2))
  obtain ⟨t,ht,ht'⟩ := NormLift.crt cp z w
  refine ⟨t,?_⟩
  intro r hr
  have ed := ht.trans (hr.of_dvd (dvd_mul_right ..))
  have ew := ht'.trans (hr.of_dvd (dvd_mul_left ..))
  have eu := hw.trans (ew.of_dvd (dvd_mul_right ..))
  have ev := hw'.trans (ew.of_dvd (dvd_mul_left ..))
  rw [S.first] at eu
  rw [S.second,mul_pow] at ev
  have ea := hu.trans (eu.of_dvd (dvd_mul_right ..))
  have eb := hu'.trans (eu.of_dvd (dvd_mul_left ..))
  have ec := hv.trans (ev.of_dvd (dvd_mul_right ..))
  have ee := hv'.trans (ev.of_dvd (dvd_mul_left ..))
  refine ⟨(((ed.pow 2).mul_left 3).add_left C).dvd_iff.mp hz,
    ((ea.pow 2).add_left C).dvd_iff.mp (dvd_trans d₁ hx),eb.dvd_iff.mp (dvd_zero _),?_,
    dvd_trans (dvd_pow_self _ (by decide : 2≠0)) (ee.dvd_iff.mp (dvd_zero _))⟩
  unfold liftTerm at hy ⊢
  exact (((ec.pow 2).add_left C).mul_left (2*p.l*p.H) |>.sub_left (p.q*(p.u*p.v))).dvd_iff.mp hy

theorem Choice.coprime (S : p.Choice a b c d) (h : p.Fits a b c d r) :
    IsCoprime (a*c) r := by
  have ac := p.u₀_C.of_isCoprime_of_dvd_left (show a ∣ p.u₀ from ⟨b,S.first⟩)
  have e : -C ≡ r^2 [ZMOD a] := Int.modEq_iff_dvd.mpr
    (by rw [sub_neg_eq_add,add_comm]; exact h.2.1)
  rw [sq r] at e
  have cv : c ∣ p.v := ⟨d,S.second⟩
  exact (cop_mod ac.neg_right e).of_mul_right_left.mul_left
    (p.root_coprime cv (p.liftTerm_root cv h.2.2.2.1))

theorem Choice.denominator (S : p.Choice a b c d) (h : p.Fits a b c d r) (j : ℤ) :
    A n C D ∣ 3*(j*r) ↔ a*c ∣ j := by
  rw [p.reduced_iff,S.first,S.second]
  have cp := p.u₀_v
  rw [S.first,S.second] at cp
  have cr := S.coprime h
  constructor
  · rintro ⟨h₁,h₂⟩
    apply cr.dvd_of_dvd_mul_right
    exact cp.of_mul_left_left.of_mul_right_left.mul_dvd
      (dvd_trans (dvd_mul_right ..) h₁) (dvd_trans (dvd_mul_right ..) h₂)
  intro hj
  exact ⟨mul_dvd_mul (dvd_trans (dvd_mul_right ..) hj) h.2.2.1,
    mul_dvd_mul (dvd_trans (dvd_mul_left ..) hj) h.2.2.2.2⟩

theorem Choice.progression (S : p.Choice a b c d) :
    ∃ t : ℤ, ∀ r : ℤ, t ≡ r [ZMOD D*(p.u₀*p.v^2)] →
      (∀ j : ℤ, A n C D ∣ 3*(j*r) ↔ a*c ∣ j) ∧
        ∃ Y d : ℤ, ∃ V : Eis, Row n C D r Y d 1 V U := by
  obtain ⟨t,ht⟩ := S.residue
  refine ⟨t,?_⟩
  intro r hr
  have h := ht r hr
  have w := (p.choice_iff (r:=r)).mpr ⟨a,b,c,d,S,h⟩
  obtain ⟨hd,j,z,hj,hz⟩ := p.integral_iff.mp w
  obtain ⟨l,hl⟩ := p.third_exists hj hz
  have dv : A n C D ∣ r*B n C D r := ⟨_,p.tilt_eq hj⟩
  obtain ⟨Y,hy⟩ := base_select p.seed.data hd dv
  obtain ⟨d',hd'⟩ := factor_select p.seed.data hd dv
  exact ⟨S.denominator h,Y,d',p.pair j z l,
    row_of_equations p.seed.data hy (by simpa using hd') (p.pair_eq hj hz hl)⟩

#print axioms Choice.residue
#print axioms Choice.denominator
#print axioms Choice.progression

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra

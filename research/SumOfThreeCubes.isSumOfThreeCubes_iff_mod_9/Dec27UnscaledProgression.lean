import Dec27UnscaledFit

/-! The integral progression of sextic parameters for the adjusted scale. -/
namespace ThreeCubesResearch.Unscaled
open GUCone.Approx

variable {n d q c l w m t z : ℤ}

theorem Scale.div_top (h : Scale n d q c) (hd : IsCoprime (P c l) d)
    (ht : 3*d*t ≡ 8*q*l^2 [ZMOD P c l]) : P c l ∣ top d q c l t := by
  have he : 2*L c l ≡ -9*l [ZMOD P c l] :=
    Int.modEq_iff_dvd.mpr ⟨-l,by unfold L P;ring⟩
  have ht2 : 9*d*t^2 ≡ -8*l [ZMOD P c l] := by
    apply cancel hd
    rw [show d*(9*d*t^2)=(3*d*t)^2 by ring]
    refine (ht.pow 2).trans (Int.modEq_iff_dvd.mpr ⟨-8*d*l,?_⟩)
    unfold P rho
    linear_combination -64*l^4*h.sq
  have hr : 4*mid q c l t ≡ 9 [ZMOD P c l] := by
    rw [show 4*mid q c l t=(2*L c l)^2*(q^2*t^2)-4*P c l by unfold mid;ring]
    refine (((he.pow 2).mul_right _).sub_right _).trans ?_
    rw [h.sq,show (-9*l)^2*(d*c*t^2)=9*d*t^2*(9*c*l^2) by ring]
    refine ((ht2.mul_right _).sub_right _).trans ?_
    exact Int.modEq_iff_dvd.mpr ⟨13,by unfold P rho;ring⟩
  have eq : 16*0 ≡ 16*top d q c l t [ZMOD P c l] := by
    obtain ⟨g,hg⟩ := (hr.pow 2).dvd
    obtain ⟨b,hb⟩ := ht2.dvd
    obtain ⟨a,ha⟩ := he.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨8*a-9*b-d*t^2*g,?_⟩
    unfold top
    linear_combination 8*ha-9*hb-d*t^2*hg
  have co : IsCoprime (P c l) 2 := ⟨1,-4*rho c l,by unfold P;ring⟩
  have co16 : IsCoprime (P c l) 16 := by
    rw [show (16:ℤ)=2^4 by decide]
    exact co.pow_right
  simpa using (cancel co16 eq).dvd

theorem params (hl : l ≡ z [ZMOD m]) :
    P c l ≡ P c z [ZMOD m] ∧ L c l ≡ L c z [ZMOD m] := by
  have e : rho c l ≡ rho c z [ZMOD m] := (hl.pow 3).mul_left _
  exact ⟨(e.mul_left 8).add_left 1,(hl.mul_left 4).mul (e.sub_right 1)⟩

theorem top_congr (hl : l ≡ z [ZMOD m]) (ht : t ≡ w [ZMOD m]) :
    top d q c l t ≡ top d q c z w [ZMOD m] := by
  obtain ⟨ep,el⟩ := params (c:=c) hl
  have em : mid q c l t ≡ mid q c z w [ZMOD m] :=
    (((el.mul_left q).pow 2).mul (ht.pow 2)).sub ep
  exact (((ht.pow 2).mul_left d).mul (em.pow 2)).sub el

theorem Scale.parameter (h : Scale n d q c) (h3 : 3∣m)
    (hc : IsCoprime m (P c l)) :
    ∃ t₀ : ℤ, ∀ t : ℤ, t ≡ t₀ [ZMOD m * P c l] →
      t ≡ 1 [ZMOD m] ∧ ∃ S : ℤ, P c l * S = q*top d q c l t := by
  have c3 := (coprime_factor hc h3).symm
  have hd : IsCoprime (P c l) d := by
    rcases h.cases with e|⟨e,_⟩ <;> rw [e]
    · exact isCoprime_one_right
    exact c3
  obtain ⟨i,hi⟩ := inverse_mod (c3.mul_right hd)
  obtain ⟨t₀,h1,h2⟩ := crt hc 1 (i*(8*q*l^2))
  refine ⟨t₀,fun t ht => ⟨(ht.of_dvd (dvd_mul_right _ _)).trans h1,?_⟩⟩
  have e : 3*d*t ≡ 8*q*l^2 [ZMOD P c l] := by
    refine (((ht.of_dvd (dvd_mul_left _ _)).trans h2).mul_left _).trans ?_
    rw [←mul_assoc]
    simpa only [one_mul] using hi.mul_right (8*q*l^2)
  obtain ⟨S,hS⟩ := h.div_top hd e
  exact ⟨q*S, by rw [hS];ring⟩

#print axioms Scale.parameter
end ThreeCubesResearch.Unscaled

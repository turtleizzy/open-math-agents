import Dec27DicksonLocal

/-! One progression of integral sextic totals with all local conditions. -/

namespace ThreeCubesResearch.Dickson
open GUCone.Approx
variable {n l t t₀ s : ℤ}

theorem div_top (ht : 3*t ≡ 8*n*l^2 [ZMOD P n l]) : P n l ∣ top n l t := by
  have he : 2*L n l ≡ -9*l [ZMOD P n l] :=
    Int.modEq_iff_dvd.mpr ⟨-l,by unfold L P;ring⟩
  have ht2 : (3*t)^2 ≡ -8*l [ZMOD P n l] := (ht.pow 2).trans
    (Int.modEq_iff_dvd.mpr ⟨-8*l,by unfold P r;ring⟩)
  have he2 := (he.pow 2).mul_right (n^2*t^2)
  have hr : 4*mid n l t ≡ 9 [ZMOD P n l] := by
    obtain ⟨a,ha⟩ := he2.dvd
    obtain ⟨b,hb⟩ := ht2.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨a+9*n^2*l^2*b+13,?_⟩
    unfold mid P r at *
    linear_combination ha+9*n^2*l^2*hb
  have eq : 16*0 ≡ 16*top n l t [ZMOD P n l] := by
    obtain ⟨c,hc⟩ := (hr.pow 2).dvd
    obtain ⟨b,hb⟩ := ht2.dvd
    obtain ⟨a,ha⟩ := he.dvd
    apply Int.modEq_iff_dvd.mpr
    refine ⟨n*(8*a-9*b-t^2*c),?_⟩
    unfold top
    linear_combination n*(8*ha-9*hb-t^2*hc)
  have co : IsCoprime (P n l) 2 := ⟨1,-4*r n l,by unfold P;ring⟩
  have co16 : IsCoprime (P n l) 16 := by
    rw [show (16:ℤ)=2^4 by decide]
    exact co.pow_right
  simpa using (cancel co16 eq).dvd

theorem step_top {m : ℤ} (e : t ≡ t₀ [ZMOD m]) :
    top n l t ≡ top n l t₀ [ZMOD m] := by
  have h : mid n l t ≡ mid n l t₀ [ZMOD m] :=
    ((e.pow 2).mul_left _).sub (Int.ModEq.refl _)
  exact (((e.pow 2).mul (h.pow 2)).sub (Int.ModEq.refl _)).mul_left _

structure Chart (n l t₀ : ℤ) : Prop where
  ng : n ≠ 0
  base : 2 ≤ l
  good : ∀ t : ℤ, t ≡ t₀ [ZMOD 1890 * P n l] →
    ∃ S : ℤ, P n l * S = top n l t ∧ Local n S

theorem chart (hn : n ≠ 0) (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ l t₀ : ℤ, Chart n l t₀ := by
  obtain ⟨s,l,gl,dl,e3,e27,hs⟩ := prepare27 h4 h5
  have c3 : IsCoprime 3 (P n l) := coprime_mod e3 ⟨0,1,by ring⟩
  have c27 : IsCoprime 27 (P n l) := by
    rw [show (27:ℤ)=3^3 by decide]
    exact c3.pow_left
  have e70 : P n l ≡ 1 [ZMOD 70] := by
    obtain ⟨k,hk⟩ := dl
    rw [hk]
    exact Int.modEq_iff_dvd.mpr ⟨-8*n^2*k*(70*k)^2,by unfold P r;ring⟩
  have c70 : IsCoprime 70 (P n l) := coprime_mod e70 ⟨0,1,by ring⟩
  have c : IsCoprime 1890 (P n l) := c27.mul_left c70
  obtain ⟨i,hi⟩ := inverse_mod c3.symm
  obtain ⟨t₀,h1,h2⟩ := crt c 1 (i*(8*n*l^2))
  refine ⟨l,t₀,hn,gl,?_⟩
  intro t ht
  have et : t ≡ 1 [ZMOD 1890] := (ht.of_dvd (dvd_mul_right _ _)).trans h1
  have u : 3*t ≡ 8*n*l^2 [ZMOD P n l] := by
    refine (((ht.of_dvd (dvd_mul_left _ _)).trans h2).mul_left 3).trans ?_
    rw [←mul_assoc]
    simpa only [one_mul] using hi.mul_right (8*n*l^2)
  obtain ⟨S,hS⟩ := div_top u
  refine ⟨S,hS.symm,hs S (cancel c27 ?_) (cancel c70 ?_)⟩
  · rw [←hS]
    exact (step_top (et.of_dvd (by decide))).trans e27.symm
  · have eL : L n l ≡ 0 [ZMOD 70] := by
      apply Int.modEq_iff_dvd.mpr
      rw [zero_sub, dvd_neg]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dl _) _
    have em : mid n l 1 ≡ -1 [ZMOD 70] := by
      simpa [mid] using ((((eL.pow 2).mul_left (n^2)).mul_right (1:ℤ)).sub e70)
    have ev : top n l 1 ≡ n [ZMOD 70] := by
      have hx := (((em.pow 2).sub eL).mul_left n)
      norm_num at hx
      simpa [top] using hx
    rw [←hS]
    exact (step_top (et.of_dvd (by decide))).trans (ev.trans (by simpa using e70.symm.mul_right n))

#print axioms chart
end ThreeCubesResearch.Dickson

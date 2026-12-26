import Dec26SymbolNorm

/-! Descent on the coefficient to prove a product relation between
the cubic symbols on a primitive Eisenstein norm. -/
namespace ThreeCubesResearch.InertSymbol
open EisensteinResidual EisensteinCube InertResidualFactors QuadraticAlgebra DyadicNorm
variable {l : List ℕ}

theorem reduce {C : Eis} {D L t : ℤ} (hD : D ≠ 0)
    (conj : IsCoprime C (star C)) (h3 : ¬3∣C.norm) (him : 3∣C.im)
    (cop : IsCoprime C.norm L) (eq : C.norm*L=D*t^3)
    (ok : ∀ q∈l, Inert q ∧ ¬(q:ℤ)∣C.norm)
    (good : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → (p:ℤ)∣C.norm →
      p%3=1 ∧ ∃ u : ZMod p, u^3=l.prod) :
    Product l C 1 := by
  by_cases h : IsCoprime D C.norm
  · have hd : D∣L := h.dvd_of_dvd_mul_left ⟨t^3,eq⟩
    obtain ⟨s,hs⟩ := hd
    have cs := cop.of_isCoprime_of_dvd_right (show s∣L from ⟨D,by rw [hs];ring⟩)
    have he : C.norm*s=t^3 := by
      apply mul_left_cancel₀ hD
      rw [hs] at eq
      linear_combination eq
    obtain ⟨w,hw⟩ := cube_of_coprime cs he
    exact cube_product conj h3 him hw ok
  obtain ⟨p,hp,hd,hc⟩ := common_prime h
  obtain ⟨sp,hp'⟩ := good p hp hd hc
  obtain ⟨A,B,e,hn,hi,hprod⟩ := InertSymbol.factor hp sp (fun q hq => (ok q hq).1) hp' hc
  obtain ⟨d,hpd⟩ := hd
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have dn : d≠0 := by intro hz; apply hD; rw [hpd,hz,mul_zero]
  have ha : ¬3∣A.norm := fun h => h3 (by rw [e,map_mul]; exact dvd_mul_of_dvd_left h _)
  have hb : 3∣B.im := im_cancel hi (by rw [←e];exact him) ha
  have hbn : B.norm ∣ C.norm := by rw [e,map_mul]; exact dvd_mul_left _ _
  have cn : IsCoprime B (star B) := by
    apply (conj.of_isCoprime_of_dvd_left (show B∣C by rw [e]; exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
    rw [e,star_mul]
    exact dvd_mul_right _ _
  have e' : B.norm*L=d*t^3 := by
    apply mul_left_cancel₀ pn
    rw [e,map_mul,hn,hpd] at eq
    linear_combination eq
  have dg : d∣D := ⟨p,by rw [hpd];ring⟩
  have hg : ∀ p : ℕ, p.Prime → (p:ℤ)∣d → (p:ℤ)∣B.norm →
      p%3=1 ∧ ∃ u : ZMod p, u^3=l.prod :=
    fun l hl hd' hb' => good l hl (dvd_trans hd' dg) (dvd_trans hb' hbn)
  have hq : ∀ q∈l, Inert q ∧ ¬(q:ℤ)∣B.norm :=
    fun q hq => ⟨(ok q hq).1,fun h => (ok q hq).2 (dvd_trans h hbn)⟩
  have ih := reduce dn cn (fun h => h3 (dvd_trans h hbn)) hb
    (cop.of_isCoprime_of_dvd_left hbn) e' hq hg
  rw [e]
  simpa using combine hprod ih
termination_by D.natAbs
decreasing_by
  rw [hpd,Int.natAbs_mul,Int.natAbs_natCast]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr dn)

def Cubic (l : List ℕ) (D : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ)∣D → ∃ u : ZMod p, u^3=l.prod

theorem product_coord {a b D L t : ℤ} (hD : D ≠ 0) (good : Cubic l D)
    (hab : IsCoprime a b) (h3 : ¬3∣Q a b) (him : 3∣b)
    (cop : IsCoprime (Q a b) L) (eq : Q a b*L=D*t^3) :
    (∀ q∈l, Inert q) → Product l (⟨a,b⟩:Eis) 1 := by
  intro h
  let C : Eis := ⟨a,b⟩
  have hn : C.norm=Q a b := norm_formula C
  have h3' : IsCoprime 3 (Q a b) := Int.prime_three.coprime_iff_not_dvd.mpr h3
  have ok : ∀ q∈l, Inert q ∧ ¬(q:ℤ)∣C.norm := by
    intro q hq
    obtain ⟨prime,iq⟩ := h q hq
    rw [hn]
    exact ⟨⟨prime,iq⟩,(Nat.prime_iff_prime_int.mp prime).coprime_iff_not_dvd.mp
      (inert_coprime prime iq hab)⟩
  have hg : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → (p:ℤ)∣C.norm →
      p%3=1 ∧ ∃ u : ZMod p, u^3=l.prod := by
    intro p hp hd hc
    rw [hn] at hc
    have h0 : p%3 ≠ 0 := by
      intro he
      have dv : (3:ℤ)∣(p:ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero he
      exact h3 (dvd_trans dv hc)
    have h2 : p%3≠2 := fun he =>
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (inert_coprime hp he hab)) hc
    exact ⟨by omega,good p hp (by omega) hd⟩
  exact reduce hD (conjugates_coprime hab h3') (by rw [hn]; exact h3) him
    (by rw [hn]; exact cop) (by rw [hn];exact eq) ok hg


end ThreeCubesResearch.InertSymbol

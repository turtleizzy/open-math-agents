import Dec26DyadicNorm

/-! Remove the common prime factors of the coefficient and the norm, retaining
coprimality of the conjugates and the residue of the imaginary coordinate. -/

namespace ThreeCubesResearch.DyadicNorm
open EisensteinResidual EisensteinCube InertResidualFactors QuadraticAlgebra

theorem common_prime {a b : ℤ} (h : ¬IsCoprime a b) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ)∣a ∧ (p:ℤ)∣b := by
  have hn : a.natAbs.gcd b.natAbs ≠ 1 :=
    fun he => h (Int.isCoprime_iff_gcd_eq_one.mpr he)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hp'
  exact ⟨p,hp,Int.natCast_dvd.mpr ha,Int.natCast_dvd.mpr hb⟩

theorem reduce_norm {C : Eis} {D L t : ℤ} (hD : D ≠ 0)
    (conj : IsCoprime C (star C)) (h3 : ¬3∣C.norm) (him : 3∣C.im)
    (cop : IsCoprime C.norm L) (eq : C.norm*L=D*t^3)
    (good : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → (p:ℤ)∣C.norm → Principal p) :
    6∣C.im := by
  by_cases h : IsCoprime D C.norm
  · have hd : D∣L := h.dvd_of_dvd_mul_left ⟨t^3,eq⟩
    obtain ⟨s,hs⟩ := hd
    have cs := cop.of_isCoprime_of_dvd_right (show s∣L from ⟨D,by rw [hs];ring⟩)
    have he : C.norm*s=t^3 := by
      apply mul_left_cancel₀ hD
      rw [hs] at eq
      linear_combination eq
    obtain ⟨w,hw⟩ := cube_of_coprime cs he
    exact cube_case conj h3 him hw
  obtain ⟨p,hp,hd,hc⟩ := common_prime h
  obtain ⟨A,B,e,hn,h6⟩ := factor hp (good p hp hd hc) hc
  obtain ⟨d,hpd⟩ := hd
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have dn : d≠0 := by intro hz; apply hD; rw [hpd,hz,mul_zero]
  have ha : ¬3∣A.norm := fun h => h3 (by rw [e,map_mul]; exact dvd_mul_of_dvd_left h _)
  have hb : 3∣B.im := im_cancel (dvd_trans (by decide : (3:ℤ)∣6) h6) (by rw [←e];exact him) ha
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
  have hg : ∀ l : ℕ, l.Prime → (l:ℤ)∣d → (l:ℤ)∣B.norm → Principal l :=
    fun l hl hd' hb' => good l hl (dvd_trans hd' dg) (dvd_trans hb' hbn)
  rw [e]
  exact im_mul_dvd h6 (reduce_norm dn cn (fun h => h3 (dvd_trans h hbn)) hb
    (cop.of_isCoprime_of_dvd_left hbn) e' hg)
termination_by D.natAbs
decreasing_by
  rw [hpd,Int.natAbs_mul,Int.natAbs_natCast]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr dn)

def Supported (d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ) ∣ d → Principal p

theorem coord {a b D L t : ℤ} (hD : D ≠ 0) (good : Supported D)
    (hab : IsCoprime a b) (h3 : ¬3∣Q a b) (him : 3∣b)
    (cop : IsCoprime (Q a b) L) (eq : Q a b*L=D*t^3) :
    6 ∣ b := by
  let C : Eis := ⟨a,b⟩
  have hn : C.norm=Q a b := norm_formula C
  have h3' : IsCoprime 3 (Q a b) := Int.prime_three.coprime_iff_not_dvd.mpr h3
  have hg : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → (p:ℤ)∣C.norm → Principal p := by
    intro p hp hd hc
    rw [hn] at hc
    have h0 : p%3 ≠ 0 := by
      intro he
      have dv : (3:ℤ)∣(p:ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero he
      exact h3 (dvd_trans dv hc)
    have h2 : p%3≠2 := fun he =>
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (inert_coprime hp he hab)) hc
    exact good p hp (by omega) hd
  exact reduce_norm hD (conjugates_coprime hab h3') (by rw [hn]; exact h3) him
    (by rw [hn]; exact cop) (by rw [hn];exact eq) hg

end ThreeCubesResearch.DyadicNorm

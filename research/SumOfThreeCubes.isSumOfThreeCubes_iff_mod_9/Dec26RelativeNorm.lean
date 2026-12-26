import Dec26CubicTrivial
import Dec26Image63Norm

/-! Only the prime factors of the coefficient need to be tested when a
primitive norm is multiplied by a coprime number to give D times a cube. -/
namespace ThreeCubesResearch.RelativeNorm
open EisensteinResidual EisensteinCube InertResidualFactors QuadraticAlgebra DyadicNorm
open CubicLocal CubicJacobi PrimeImage

variable {l : List ℕ}

theorem factor {C : Eis} {p : ℕ} (hp : p.Prime) (sp : p%3=1)
    (r : Regular l C) (good : ∃ u : ZMod p, u^3=l.prod) (hd : (p:ℤ)∣C.norm) :
    ∃ A B : Eis, C=A*B ∧ A.norm=(p:ℤ) ∧ (3:ℤ)∣A.im ∧ Balanced l A := by
  let : Fact p.Prime := ⟨hp⟩
  have dv : 3∣Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
  obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv primitive_root
  let P := jacobiSum χ χ
  have hn : P.norm=(p:ℤ) := norm_sum ho
  have hi : (3:ℤ)∣P.im := im_three (ho ▸ pow_orderOf_eq_one χ) dv
  have hdiv : P.norm ∣ C.norm := hn.symm ▸ hd
  have ha : Balanced l P := jacobi_balanced sp ho (r.of_dvd hdiv) good
  obtain ⟨B,h|h⟩ := factor_primary (Nat.prime_iff_prime_int.mp hp) P C hn hd
  · exact ⟨P,B,h,hn,hi,ha⟩
  · exact ⟨star P,B,h,by simpa using hn,by simpa using hi,ha.conj⟩

theorem cube_product {C : Eis} (cop : IsCoprime C (star C)) (hn : ¬3∣C.norm)
    (him : 3∣C.im) {w : ℤ} (hc : C.norm=w^3)
    (good : Regular l C) : Balanced l C := by
  have prod : C*star C=(w:Eis)^3 := by
    rw [←algebraMap_norm_eq_mul_star,hc]; simp
  obtain ⟨d,e,he⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have h6 := im_cube d
  have h3 : (3:ℤ)∣(d^3).im := dvd_trans (by decide : (3:ℤ)∣6) h6
  have hn' : ¬(3:ℤ)∣(d^3).norm := by
    intro hh
    apply hn
    rw [←he,map_mul]
    exact dvd_mul_of_dvd_left hh _
  have hu := im_cancel (B:=(e:Eis)) h3 (he.symm ▸ him) hn'
  have hz : (e:Eis).im=0 := by
    have hh := unit_cases e
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hh
    rcases hh with h|h|h|h|h|h <;> rw [h.2] at hu ⊢ <;> norm_num at *
  have hd : (d^3).norm ∣ C.norm := by rw [←he,map_mul];exact dvd_mul_right _ _
  have hu' : (e:Eis).norm ∣ C.norm := by rw [←he,map_mul];exact dvd_mul_left _ _
  rw [←he]
  exact (cube_balanced (good.of_dvd hd)).mul (scalar_balanced (good.of_dvd hu') hz)

theorem reduce {C : Eis} {D L t : ℤ} (hD : D ≠ 0)
    (conj : IsCoprime C (star C)) (h3 : ¬3∣C.norm) (him : 3∣C.im)
    (cop : IsCoprime C.norm L) (eq : C.norm*L=D*t^3)
    (ok : Regular l C)
    (good : ∀ p : ℕ, p.Prime → (p:ℤ)∣D → (p:ℤ)∣C.norm →
      p%3=1 ∧ ∃ u : ZMod p, u^3=l.prod) :
    Balanced l C := by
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
  obtain ⟨A,B,e,hn,hi,hprod⟩ := factor hp sp ok hp' hc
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
  have hq := ok.of_dvd hbn
  have ih := reduce dn cn (fun h => h3 (dvd_trans h hbn)) hb
    (cop.of_isCoprime_of_dvd_left hbn) e' hq hg
  rw [e]
  exact hprod.mul ih
termination_by D.natAbs
decreasing_by
  rw [hpd,Int.natAbs_mul,Int.natAbs_natCast]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr dn)

end ThreeCubesResearch.RelativeNorm

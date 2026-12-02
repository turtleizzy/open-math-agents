import PrimeDenominatorClasses

/-! Congruences for normalized tangent denominators at three. A tangent
direction at infinity with all coordinates congruent to those of its
center, up to sign modulo three, determines the next denominator class
modulo nine. -/
namespace ThreeCubesResearch.TangentResidueNine

open CubicPath TangentPencil PrimeDenominatorForms PrimeDenominatorClasses

private theorem taylor {p u s : ℤ} (sg : s=1 ∨ s= -1) (h : 3 ∣ u-s*p) :
    27 ∣ u^3-3*p^2*u+2*s*p^3 := by
  obtain ⟨k,hk⟩ := h
  have eu : u=s*p+3*k := by linarith
  refine ⟨k^2*(k+s*p),?_⟩
  rcases sg with rfl | rfl <;> rw [eu] <;> ring

theorem normalized_class {k g f s : ℤ} {P U : Point ℤ} (sg : s=1 ∨ s= -1)
    (hp : On (3*k) P) (ht : mix (3*k) P U=0) (hz : U 3=0)
    (hu : ∀ i : Fin 3, 3∣U i.castSucc-s*P i.castSucc)
    (hraw : surface (3*k) U*P 3=3*g*f) :
    9 ∣ g*f+2*s*k*(P 3)^4 := by
  obtain ⟨a,ea⟩ := taylor sg (hu 0)
  obtain ⟨b,eb⟩ := taylor sg (hu 1)
  obtain ⟨c,ec⟩ := taylor sg (hu 2)
  change U 0^3-3*P 0^2*U 0+2*s*P 0^3=27*a at ea
  change U 1^3-3*P 1^2*U 1+2*s*P 1^3=27*b at eb
  change U 2^3-3*P 2^2*U 2+2*s*P 2^3=27*c at ec
  refine ⟨(a+b+c)*P 3,?_⟩
  unfold On at hp; unfold mix at ht; unfold surface at hraw
  rw [hz] at ht hraw
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination (P 3)*(ea+eb+ec+3*ht-2*s*hp)-hraw

/-- Complete a specified tangent at infinity without changing its
normalized first denominator. -/
theorem complete {n g h : ℤ} {P U A : Point ℤ} (hp : On n P)
    (hd : P 3≠0) (hp0 : P 0≠0) (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2)
    (h12 : P 1^2≠P 2^2) (hprim : TangentLifts.PrimitiveNumerators P)
    (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (hU : mix n P U=0) (hu3 : U 3=0) (hF : surface n U≠0) (hgh : g*h=6)
    (hA : third n P U=scale g A) (hA6 : IsCoprime (A 3) 6) :
    ∃ B C D : Point ℤ, A 3≠0 ∧ IsCoprime (A 3) (D 3) ∧
      Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)) ∧
      ∀ x y : ℤ, On n (atBinary A B C D x y) := by
  obtain ⟨S,hs3,hs⟩ := TangentLifts.normal_section n P hprim
  have ha : A 3≠0 := by
    intro e; have h0 : IsCoprime (0:ℤ) 6 := e ▸ hA6
    norm_num [Int.isCoprime_iff_gcd_eq_one] at h0
  let M := (A 3).natAbs
  have hm : M≠0 := Int.natAbs_ne_zero.mpr ha
  have h5 (p : ℕ) (mem : p∈M.primeFactors) : 5≤p := by
    have hp' := Nat.prime_of_mem_primeFactors mem
    have hpd : (p:ℤ)∣A 3 := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors mem)
    by_contra! hl
    have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp')
    apply pp.not_isUnit (hA6.isUnit_of_dvd' hpd ?_)
    interval_cases p <;> first | contradiction | decide
  obtain ⟨V,hV,hUV⟩ := TangentLifts.away n P S M hm h5 hs hp hc
  apply complete_directions hp hd hp0 h01 h02 h12 hU hu3 hF hV hgh hA hA6
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast] at hUV
  exact Int.isCoprime_iff_gcd_eq_one.2 hUV

end ThreeCubesResearch.TangentResidueNine

import Dec26RelativeNorm
import Dec26SymbolDescent

/-! The relative character condition survives cancellation in either
the coefficient or the denominator, even for nonprimitive pairs. -/
namespace ThreeCubesResearch.TripleReciprocity
open EisensteinResidual QuadraticAlgebra CubicLocal DyadicNorm
open EisensteinCube InertResidualFactors
variable {l : List ℕ}

theorem norm_three {a b : ℤ} (hs : ¬3∣a+b) : ¬3∣(factor a b).norm := by
  intro hd
  have h : (3:ℤ)∣(a+b)^2 := by
    rw [show (a+b)^2=(factor a b).norm+3*(a*b) by rw [norm_factor];ring]
    exact dvd_add hd (dvd_mul_right _ _)
  exact hs (Int.prime_three.dvd_of_dvd_pow h)

theorem primitive {a b D t : ℤ} (nz : D≠0) (hs : ¬3∣a+b) (hi : 3∣a-b)
    (eq : a^3+b^3=D*t^3) (r : Regular l (factor a b)) (good : InertSymbol.Cubic l D)
    (hab : IsCoprime a b) : Balanced l (factor a b) := by
  have h3 := norm_three hs
  have hc : IsCoprime (-b) (a-b) := by
    obtain ⟨u,v,hu⟩ := hab
    exact ⟨-u-v,u,by linear_combination hu⟩
  have hn : (factor a b).norm=Q (-b) (a-b) := norm_formula _
  have co : IsCoprime (factor a b) (star (factor a b)) :=
    conjugates_coprime hc (Int.prime_three.coprime_iff_not_dvd.mpr (by rw [hn] at h3; exact h3))
  have cp : IsCoprime (factor a b).norm (a+b) := by
    rw [norm_factor]
    exact (sum_coprime hab hs).symm
  apply RelativeNorm.reduce nz co h3 hi cp ((sum_factor a b).trans eq) r
  intro p hp hd hq
  have h0 : p%3≠0 := by
    intro h
    have ht : (3:ℤ)∣(p:ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h
    exact h3 (dvd_trans ht hq)
  have h2 : p%3≠2 := by
    intro h
    rw [hn] at hq
    exact (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp (inert_coprime hp h hc) hq
  exact ⟨by omega,good p hp (by omega) hd⟩

theorem pair {a b D t : ℤ} (nz : D≠0) (hs : ¬3∣a+b) (hi : 3∣a-b)
    (eq : a^3+b^3=D*t^3) (r : Regular l (factor a b)) (good : InertSymbol.Cubic l D) :
    Balanced l (factor a b) := by
  by_cases hab : IsCoprime a b
  · exact primitive nz hs hi eq r good hab
  obtain ⟨p,hp,⟨x,hx⟩,⟨y,hy⟩⟩ := common_prime hab
  let P : Eis := ⟨p,0⟩
  have ep : factor a b=P*factor x y := by ext <;> simp [factor,P,hx,hy]; ring
  have sd : a+b=(p:ℤ)*(x+y) := by rw [hx,hy,mul_add]
  have ns : ¬3∣x+y := fun h => hs (by rw [sd];exact dvd_mul_of_dvd_right h _)
  have small : (x+y).natAbs < (a+b).natAbs := by
    rw [sd,Int.natAbs_mul,Int.natAbs_natCast]
    have nn : x+y≠0 := fun he => ns (he.symm ▸ dvd_zero _)
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr nn)
  have dp : P.norm∣(factor a b).norm := by rw [ep,map_mul];exact dvd_mul_right _ _
  have df : (factor x y).norm∣(factor a b).norm := by rw [ep,map_mul];exact dvd_mul_left _ _
  have ni : 3∣x-y := im_cancel (B:=factor x y) (A:=P) (dvd_zero _) (ep ▸ hi)
    (fun h => norm_three hs (dvd_trans h dp))
  have mult : (p:ℤ)^3*(x^3+y^3)=D*t^3 := by
    rw [hx,hy] at eq
    linear_combination eq
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hpc := pow_ne_zero 3 hpr.ne_zero
  rw [ep]
  apply (scalar_balanced (r.of_dvd dp) rfl).mul
  by_cases ht : (p:ℤ)∣t
  · obtain ⟨u,hu⟩ := ht
    have he : x^3+y^3=D*u^3 := by
      apply mul_left_cancel₀ hpc
      rw [hu] at mult
      linear_combination mult
    exact pair nz ns ni he (r.of_dvd df) good
  · have cop : IsCoprime ((p:ℤ)^3) (t^3) :=
      (hpr.coprime_iff_not_dvd.mpr ht).pow_left.pow_right
    obtain ⟨d,he⟩ := cop.dvd_of_dvd_mul_right ⟨x^3+y^3,mult.symm⟩
    have nd : d≠0 := fun hz => nz (by rw [he,hz,mul_zero])
    have hg : InertSymbol.Cubic l d := fun q hq iq dv =>
      good q hq iq (dvd_trans dv ⟨(p:ℤ)^3,by rw [he];ring⟩)
    have e' : x^3+y^3=d*t^3 := by
      apply mul_left_cancel₀ hpc
      rw [he] at mult
      linear_combination mult
    exact pair nd ns ni e' (r.of_dvd df) hg
termination_by (a+b).natAbs
decreasing_by all_goals exact small

end ThreeCubesResearch.TripleReciprocity

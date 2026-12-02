import UniformPrimeProgressions
import SpliceSupport

/-! Primitive values of a fixed binary cubic in the first endpoint's
congruence class, avoiding a fixed resultant. No infinitude-of-primes
input is involved. -/
namespace ThreeCubesResearch.CompositeCubicValues
open PrimeDenominatorForms

private theorem large (α β γ δ : ℤ) (ha : 0<α) (L : ℕ) :
    ∃ K : ℤ, ∀ t : ℤ, K≤t → (L:ℤ)<α*t^3+β*t^2+γ*t+δ := by
  refine ⟨|β|+|γ|+|δ|+L+1,fun t ht => ?_⟩
  have t1 : 1≤t := by have := abs_nonneg β; have := abs_nonneg γ; have := abs_nonneg δ; omega
  have t0 : 0≤t := by omega
  have h2 : 0≤t^2-t := by nlinarith only [mul_nonneg t0 (sub_nonneg.2 t1)]
  have h1 : 0≤t^2-1 := by nlinarith
  nlinarith only [mul_nonneg (show 0≤α-1 by omega) (pow_nonneg t0 3),
    mul_nonneg (show 0≤β+|β| by have := neg_abs_le β; omega) (sq_nonneg t),
    mul_nonneg (abs_nonneg γ) h2,mul_nonneg (show 0≤γ+|γ| by have := neg_abs_le γ; omega) t0,
    mul_nonneg (abs_nonneg δ) h1,neg_abs_le δ,
    mul_nonneg (sub_nonneg.2 ht) (sq_nonneg t),mul_nonneg (show 0≤(L:ℤ)+1 by positivity) h1]

theorem values {a b c d R : ℤ} (ha : a≠0) (hR : R≠0) (had : IsCoprime a d)
    {M : ℕ} (hM : M≠0) (hMa : IsCoprime (M:ℤ) a) (L : ℕ) :
    ∃ x y : ℤ, IsCoprime x y ∧ form a b c d x y ≡ a [ZMOD (M:ℤ)] ∧
      (L:ℤ)<form a b c d x y ∧ IsCoprime (form a b c d x y) R := by
  obtain ⟨j,k,hjk,hja,supp⟩ := SpliceSupport.split R.natAbs a.natAbs (Int.natAbs_ne_zero.2 hR)
  have j0 : j≠0 := fun h => hR (Int.natAbs_eq_zero.1 (by simpa [h] using hjk))
  let y : ℤ := (M:ℤ)*j
  have ay : IsCoprime a y := hMa.symm.mul_right (Int.isCoprime_iff_nat_coprime.2 (by simpa using hja.symm))
  have yp : 0<y := by dsimp [y]; positivity
  have ay' := ay
  obtain ⟨w,v,bez⟩ := ay'
  obtain ⟨K,growth⟩ := large (a^4) (b*a^2*y) (c*a*y^2) (d*y^3) (by positivity) L
  let T : ℤ := |K|+|w|+1
  let h := w+y*T
  let x := a*h
  have Tp : 0≤T := by dsimp [T]; positivity
  have big : K≤h := by
    have z := mul_nonneg (show 0≤y-1 by omega) Tp
    have u := le_abs_self K
    have rr := neg_abs_le w
    dsimp [h,T] at *
    nlinarith
  have fbig : (L:ℤ)<form a b c d x y := by
    have g := growth h big
    dsimp [form,x]
    linear_combination g
  have one : x+(v-a*T)*y=1 := by dsimp [x,h]; linear_combination bez
  have xy : IsCoprime x y := ⟨1,v-a*T,by simpa using one⟩
  have yM : (y:ZMod M)=0 := by simp [y]
  have xM : (x:ZMod M)=1 := by simpa [yM] using congrArg (Int.castRingHom (ZMod M)) one
  have fM : ((form a b c d x y:ℤ):ZMod M)=a := by simp [form,yM,xM]
  refine ⟨x,y,xy,(ZMod.intCast_eq_intCast_iff ..).1 fM,fbig,Int.isCoprime_iff_nat_coprime.2 ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp fdiv rd
  letI : Fact p.Prime := ⟨hp⟩
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have zf := (ZMod.intCast_zmod_eq_zero_iff_dvd (form a b c d x y) p).2 (Int.natCast_dvd.2 fdiv)
  by_cases ap : (p:ℤ)∣a
  · have xa : (x:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (dvd_mul_of_dvd_left ap _)
    have yd : (y:ZMod p)≠0 := fun h => pr.not_isUnit (ay.isUnit_of_dvd' ap ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))
    have dd : (d:ZMod p)≠0 := fun h => pr.not_isUnit (had.isUnit_of_dvd' ap ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h))
    exact (mul_ne_zero dd (pow_ne_zero 3 yd)) (by simpa [form,xa] using zf)
  · have jd : p∣j := (hp.dvd_mul.1 (hjk ▸ rd)).resolve_right (fun h => ap (Int.natCast_dvd.2 (supp p hp h)))
    have yz := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).2 (dvd_mul_of_dvd_right (by exact_mod_cast jd : (p:ℤ)∣(j:ℤ)) _)
    have xz : (x:ZMod p)=1 := by simpa [yz] using congrArg (Int.castRingHom (ZMod p)) one
    exact ap ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simpa [form,yz,xz] using zf))

#print axioms values
end ThreeCubesResearch.CompositeCubicValues

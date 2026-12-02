import UniformSeedData
import ThreeAdicEndpointTransfer

/-! Construction of the first endpoint from the 3-adic rows when 9 does
not divide the target. -/
namespace ThreeCubesResearch.UniformAssembly
open CubicPath UniformProjection UniformFirstPath UniformRichmond UniformEndpoints UniformPrimeProgressions
open TangentLifts UniformFiberBezout

private theorem finite_pair : ∀ (j : Fin 14) (n : ZMod 9),
    let h := firstFactor j 1 (3:ZMod 9) (3*n) 1
    h=1 ∨ h= -1 := by decide +kernel

theorem map_refl {R S : Type*} (φ : R → S) (i : Fin 3) (P : Point R) :
    φ ∘ UniformEndpoints.refl i P=UniformEndpoints.refl i (φ ∘ P) := by
  fin_cases i <;> funext t <;> fin_cases t <;> rfl

theorem refl_admits {n e : ℤ} {g m : ℕ} {P : Point ℤ} (i : Fin 3) (h : Admits n P g e m) :
    Admits n (UniformEndpoints.refl i P) g e m := by
  rw [admitted] at h ⊢
  have eq : reduce m (UniformEndpoints.refl i P)=UniformEndpoints.refl i (reduce m P) :=
    map_refl (Int.castRingHom (ZMod m)) i P
  rw [eq]
  exact refl_value i h

theorem refl_scale {R : Type*} [CommRing R] (i : Fin 3) (a : R) (P : Point R) :
    UniformEndpoints.refl i (scale a P)=scale a (UniformEndpoints.refl i P) := by
  fin_cases i <;> funext t <;> fin_cases t <;> rfl

theorem pair_scale {R : Type*} [CommRing R] (i : Fin 3) (a : R) (P : Point R) :
    pair i (scale a P)=a*pair i P := by fin_cases i <;> simp [pair,scale,mul_add]

theorem refl_numerator {R : Type*} (nz : R→Prop) (i : Fin 3) (P : Point R)
    (h : ∃ j : Fin 3, nz (P j.castSucc)) :
    ∃ j : Fin 3, nz (UniformEndpoints.refl i P j.castSucc) := by
  obtain ⟨j,h⟩ := h
  fin_cases j <;> fin_cases i <;> first | exact ⟨0,h⟩ | exact ⟨1,h⟩ | exact ⟨2,h⟩

theorem seed_of_selected {n e : ℤ} (hn : n≠0) (R : ThreeAdicEndpointTransfer.Selected n e) :
    Nonempty (SeedData n e) := by
  let i := other (omitZero R.j)
  let Y := UniformEndpoints.refl i (scale R.S R.P)
  have pair_id : pair i R.P=3^R.w*R.S := by
    have u := R.pair
    cases h : omitZero R.j <;> simpa [i,pair,other,ThreeAdicEndpointRows.pairSum,h] using u
  have product_unit {a b : ℤ} (ha : ¬3∣a) (hb : ¬3∣b) : ¬3∣a*b :=
    fun h => ((Int.prime_iff_natAbs_prime.2 (by decide : (3:ℤ).natAbs.Prime)).dvd_mul.1 h).elim ha hb
  have yd : ¬3∣Y 3 := by
    rw [show Y 3=R.S*R.P 3 by unfold Y; rw [reflD]; rfl]
    exact product_unit R.pair_unit R.denominator_unit
  have yn : ∃ z : Fin 3, ¬3∣Y z.castSucc := by
    obtain ⟨z,hz⟩ := R.numerator_unit
    exact refl_numerator (fun x : ℤ => ¬3∣x) i _ ⟨z,product_unit R.pair_unit hz⟩
  let b : ℤ := 3^(2*R.ν+R.w)
  let l : ℤ := -(3^(2*R.k))
  refine ⟨⟨R.j,R.v,3,3*n,R.e₀^2,b,l,Y,R.g,true,1,R.parameter_ne,by decide,mul_ne_zero (by decide) hn,
    pow_ne_zero _ (fun z => R.initial_unit (z ▸ dvd_zero _)),by dsimp [b]; positivity,
    neg_ne_zero.mpr (pow_ne_zero _ (by decide)),fun z => yd (z ▸ dvd_zero _),by ring,?_,?_,?_,R.content,?_⟩⟩
  · rw [R.initial]
    rw [mul_pow,←pow_mul]
    simp [l,Nat.mul_comm,mul_comm]
  · dsimp only [Y]
    rw [R.endpoint,pair_scale,pair_id,refl_scale,refl_scale]
    funext z
    simp only [scale,b,pow_add,show 2*R.ν=R.ν*2 by omega,pow_mul,i]
    ring
  · intro p hp h3
    have unit : ¬(p:ℤ)∣(3:ℤ) := by
      intro dv
      have z : p∣3 := by exact_mod_cast dv
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 z)
    have hprime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    exact ⟨unit,fun h => unit (hprime.dvd_of_dvd_pow h),fun h => unit (hprime.dvd_of_dvd_pow (dvd_neg.1 h))⟩
  · intro s hs
    have q := finite_pair R.j (n:ZMod 9)
    let f := firstFactor R.j (R.e₀^2) 3 (3*n) s
    have fz : (f:ZMod 9)=(R.e₀:ZMod 9)^2 * firstFactor R.j 1 3 (3*(n:ZMod 9)) 1 := by
      change (Int.castRingHom (ZMod 9)) (firstFactor R.j (R.e₀^2) 3 (3*n) s)=_
      rw [map_factor]
      simp [firstFactor,hs]
    have fc : f≡R.e₀^2 [ZMOD 9] ∨ f≡ -(R.e₀^2) [ZMOD 9] := by
      rcases q with q|q
      · left; apply (ZMod.intCast_eq_intCast_iff ..).1; simpa [q] using fz
      · right; apply (ZMod.intCast_eq_intCast_iff ..).1; simpa [q] using fz
    have fu : ¬3∣f := by
      have r0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd R.e₀ 3).1 R.initial_unit
      intro df
      have zf := (ZMod.intCast_zmod_eq_zero_iff_dvd f 3).2 df
      rcases fc with fc|fc <;>
        have eq := (ZMod.intCast_eq_intCast_iff ..).2 (fc.of_dvd (by decide : (3:ℤ)∣9)) <;>
        simp [zf] at eq <;> first | exact pow_ne_zero 2 r0 (by simpa using eq.symm) | exact r0 (by simpa using eq)
    left
    refine ⟨?_,fu,yd,yn,refl_admits i (R.admits f fc)⟩
    unfold badSupport
    rw [←Int.natCast_dvd]
    exact dvd_mul_of_dvd_left (dvd_mul_right 3 s) _

#print axioms seed_of_selected
end ThreeCubesResearch.UniformAssembly

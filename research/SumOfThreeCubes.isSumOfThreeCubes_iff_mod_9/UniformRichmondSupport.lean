import UniformRichmondValues

/-! Arithmetic on the two possible kinds of bad primes of a Richmond
denominator: a zero scale or a zero norm factor. -/
namespace ThreeCubesResearch.UniformRichmond
open CubicPath UniformEndpoints UniformFiberBezout TangentLifts UniformPrimeProgressions

def H {R : Type*} [CommRing R] (k s : R) := s^6-k*s^3+k^2

def support (atThree : Bool) (k s : ℤ) :=
  (((if atThree then 3 else 1)*s*H k s : ℤ)).natAbs

theorem support_iff {p : ℕ} [Fact p.Prime] (hp : p≠3) (k s : ℤ) (atThree : Bool) :
    p∣support atThree k s ↔ ((s:ZMod p)=0 ∨ H (k:ZMod p) (s:ZMod p)=0) := by
  have h3 : (3:ZMod p)≠0 := fun h => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out (p:=p.Prime))
    Nat.prime_three).1 ((CharP.cast_eq_zero_iff _ p 3).1 h))
  unfold support
  rw [←Int.natCast_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases atThree <;> simp [H,h3]

theorem degenerate_pair {K : Type*} [Field K] (h3 : (3:K)≠0) {d k s : K}
    (prim : k≠0 ∨ s≠0) (bad : s=0 ∨ H k s=0) (o : Bool) (i : Fin 3) (ne : i≠other o) :
    pair i (rho o (curve d k s 1))≠0 := by
  by_cases hs : s=0
  · subst s
    have nz : k≠0 := prim.resolve_right (by simp)
    have hB : curve d k 0 1=inf 2 (k^3) := by funext j; fin_cases j <;> simp [curve,inf] <;> ring
    rw [hB,perm_inf]
    cases o <;> fin_cases i <;> simp [other,inf,pair,nz] at *
  · have hh := bad.resolve_left hs
    have hk : k≠0 := by rintro rfl; simp [H,hs] at hh
    obtain ⟨ha,hD,hb,hc,hab,hac,hbc⟩ := RichmondArithmetic.norm_factor_fiber h3 hk hs hh d
    let a := (s^3+k)*H k s
    let b := 3*k*s^6-s^9-k^3
    let c := 3*k*s^3*(s^3-k)
    have ab : a+b≠0 := hab
    have ac : a+c≠0 := hac
    have bc : b+c≠0 := hbc
    have e : curve d k s 1= ![a,b,c,d*s^2*H k s] := by
      funext j; fin_cases j <;> simp [curve,H,a,b,c]
    rw [e]
    cases o <;> fin_cases i <;> simp [pair,rho] <;> grind [add_comm]

theorem nonzero_numerator {R : Type*} [CommRing R] [IsDomain R] {k d s a : R} (hk : k=0)
    (hs : s≠0) (ha : a≠0) (o : Bool) (i : Fin 3) :
    ∃ j : Fin 3, scale a (UniformEndpoints.refl i (rho o (curve d k s 1))) j.castSucc≠0 := by
  subst k
  by_contra! hn
  have h0 := hn 0
  have h1 := hn 1
  cases o <;> fin_cases i <;> simp_all [scale,UniformEndpoints.refl,rho,curve]

#print axioms degenerate_pair
#print axioms nonzero_numerator
end ThreeCubesResearch.UniformRichmond

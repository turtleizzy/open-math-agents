import FixedTargetGcdDescent

/-! All clearing denominators obtainable on a rational polynomial curve are
exactly the multiples of a single attainable positive integer. -/
namespace ThreeCubesResearch.PolynomialDenominatorSpectrum
open Polynomial FixedTargetGcdDescent

def Occurs (f : Fin 3 → ℚ[X]) (a : ℕ) := ∃ t : ℚ, Clears a f t

private theorem multiple {f : Fin 3 → ℚ[X]} {a b : ℕ} (hit : Occurs f a) (div : a∣b) :
    Occurs f b := by
  obtain ⟨k,rfl⟩ := div
  obtain ⟨t,ht⟩ := hit
  refine ⟨t,fun i => ?_⟩
  obtain ⟨x,ex⟩ := ht i
  refine ⟨(k:ℤ)*x,?_⟩
  push_cast
  linear_combination (k:ℚ)*ex

theorem gcd_occurs {f : Fin 3 → ℚ[X]} {a b : ℕ} (ha : 0<a)
    (aa : Occurs f a) (bb : Occurs f b) : Occurs f (a.gcd b) := by
  let g := a.gcd b
  let A := a/g
  let B := b/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have cp : IsCoprime (A:ℤ) (B:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [Int.natAbs_natCast] using
      (show A.Coprime B from Nat.coprime_div_gcd_div_gcd (m:=a) (n:=b) hg))
  let F := fun i => C (g:ℚ)*f i
  have at_point (d k : ℕ) (e : k*g=d) (v : ℚ) (ok : Clears d f v) :
      ∀ i, ∃ x : ℤ, ((k:ℤ):ℚ)*(F i).eval v=(x:ℚ) := by
    intro i
    obtain ⟨x,hx⟩ := ok i
    refine ⟨x,?_⟩
    simp only [F,eval_mul,eval_C,Int.cast_natCast,←mul_assoc,←Nat.cast_mul,e,hx]
  obtain ⟨s,hs⟩ := aa
  obtain ⟨t,ht⟩ := bb
  obtain ⟨v,w,e⟩ := FixedTargetRationalGluing.parameter F s t A B cp
    (at_point a A (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)) s hs)
    (at_point b B (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)) t ht)
  exact ⟨s+(t-s)*(v:ℚ),fun i => ⟨w i,by simpa [F,g] using e i⟩⟩

theorem spectrum (f : Fin 3 → ℚ[X]) :
    ∃ d : ℕ, 0<d ∧ Occurs f d ∧ ∀ a : ℕ, Occurs f a ↔ d∣a := by
  classical
  obtain ⟨H,nh,P,ev⟩ := RationalPolynomialGluing.clear_vector f
  have ex : ∃ a : ℕ, 0<a ∧ Occurs f a :=
    ⟨H,Nat.pos_of_ne_zero nh,0,fun i => ⟨(P i).eval 0,by simpa using (ev i 0).symm⟩⟩
  let d := Nat.find ex
  obtain ⟨hd,hit⟩ := Nat.find_spec ex
  refine ⟨d,hd,hit,fun a => ⟨fun ha => ?_,multiple hit⟩⟩
  have h : d≤d.gcd a := Nat.find_min' ex ⟨Nat.gcd_pos_of_pos_left _ hd,gcd_occurs hd hit ha⟩
  have e : d.gcd a=d := le_antisymm (Nat.gcd_le_left _ hd) h
  exact e ▸ Nat.gcd_dvd_right d a

/-- A polynomial curve containing a rational point integral at each prime
separately has an integral point. -/
theorem primewise (f : Fin 3 → ℚ[X])
    (loc : ∀ p : ℕ, p.Prime → ∃ a : ℕ, ¬p∣a ∧ Occurs f a) :
    ∃ t : ℚ, ∃ v : Fin 3 → ℤ, ∀ i,(f i).eval t=(v i:ℚ) := by
  obtain ⟨d,_,hit,all⟩ := spectrum f
  have one : d=1 := by
    by_contra ne
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨a,pa,ha⟩ := loc p pp
    exact pa (pd.trans ((all a).mp ha))
  obtain ⟨t,ht⟩ := hit
  rw [one] at ht
  choose v ev using ht
  exact ⟨t,v,fun i => by simpa using ev i⟩

#print axioms gcd_occurs
#print axioms spectrum
#print axioms primewise
end ThreeCubesResearch.PolynomialDenominatorSpectrum

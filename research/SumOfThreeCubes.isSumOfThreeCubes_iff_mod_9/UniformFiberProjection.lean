import UniformFiberBezout
import SeedCoefficients
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree

namespace ThreeCubesResearch.UniformProjection
open Polynomial UniformFiberBezout
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def seedIndex : Fin 14 → ℕ := ![1,1,2,2,3,3,3,6,6,6,12,12,12,0]
def tangents : Fin 14 → ℕ := ![0,0,0,0,0,1,2,0,0,0,0,1,2,1]
def chordScale : Fin 14 → ℤ := ![0,0,0,0,0,0,0,-97,-2,4,0,0,0,0]
def parameter : Fin 14 → F := ![2,2,1,1,2,1,1,1,1,1,1,1,1,1]

def coeffs : ℕ → Fin 4 → List ℤ
 | 1 => SeedCoefficients.family1
 | 2 => SeedCoefficients.family2
 | 3 => SeedCoefficients.family3
 | 6 => SeedCoefficients.family6
 | _ => SeedCoefficients.family12

def seed {R : Type*} [CommRing R] (j : ℕ) (x : R) (i : Fin 4) : R :=
  (coeffs j i).foldl (fun (a : R) (c : ℤ) => a*x^3+(c:R)) 0*(if i=3 then x else 1)

def tan {R : Type*} [CommRing R] (p : Fin 4 → R) (b : R) (i : Fin 4) : R :=
  let u : Fin 4 → R := ![-b*p 1^2-p 2^2,b*p 0^2,p 0^2,0]
  mix u u*p i-3*mix u p*u i

def first {R : Type*} [CommRing R] (j : Fin 14) (x : R) : Fin 4 → R :=
  let k := seedIndex j
  let u := if k=0 then rvec x else seed k x
  let v := seed k ((chordScale j:R)*x)
  let q : Fin 4 → R := if j=8 then ![v 1,v 2,v 0,v 3] else ![v 0,v 2,v 1,v 3]
  if k=6 then fun i => mix q u*u i - mix u q*q i
  else if tangents j=2 then tan (tan u 1) 28
  else if tangents j=1 then tan u 1 else u

set_option maxRecDepth 100000

theorem exact_center : ∀ (j : Fin 14) (i : Fin 4), first j (parameter j) i=point j i := by
  decide +kernel

theorem form_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin 4 → R) (o : Bool) (i : Fin 4) :
    (positiveDegreeForm p o i).map φ=positiveDegreeForm (fun z => φ (p z)) o i := by
  cases o <;> fin_cases i <;> simp [positiveDegreeForm,chord,mix,rho,rvec]

theorem form_degree {R : Type*} [CommRing R] (p : Fin 4 → R) (o : Bool) (i : Fin 4) :
    (positiveDegreeForm p o i).natDegree ≤18 := by
  cases o <;> fin_cases i <;> simp [positiveDegreeForm,chord,mix,rho,rvec] <;> compute_degree!

private def swapped {R : Type*} (o : Bool) (p : Fin 4 → R) : Fin 4 → R :=
  if o then ![p 0,p 2,p 1,p 3] else ![p 2,p 1,p 0,p 3]

private def pairsum {R : Type*} [Add R] (o : Bool) (p : Fin 4 → R) :=
  if o then p 1+p 2 else p 0+p 2

theorem form_top {R : Type*} [CommRing R] (p : Fin 4 → R) (o : Bool) (i : Fin 4) :
    (positiveDegreeForm p o i).coeff 18=729*pairsum o p*swapped o p i := by
  cases o <;> fin_cases i <;> dsimp [positiveDegreeForm,chord,mix,rho,rvec,pairsum,swapped] <;>
    compute_degree <;> first | decide | (norm_num <;> ring)

private theorem top_nonzero : ∀ j i, 729*pairsum (omitZero j) (point j)*swapped (omitZero j) (point j) i≠0 := by decide +kernel

theorem full_degree (j : Fin 14) (i : Fin 4) :
    (positiveDegreeForm (point j) (omitZero j) i).natDegree=18 :=
  natDegree_eq_of_le_of_coeff_ne_zero (form_degree _ _ _) (by rw [form_top]; exact top_nonzero j i)

#print axioms exact_center
#print axioms full_degree

private theorem horner_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x a : R) (cs : List ℤ) :
    φ (cs.foldl (fun (u : R) (c : ℤ) => u*x^3+(c:R)) a)=
      cs.foldl (fun (u : S) (c : ℤ) => u*(φ x)^3+(c:S)) (φ a) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => simp [List.foldl_cons,ih]

private theorem seed_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (j : ℕ) (x : R) (i : Fin 4) : φ (seed j x i)=seed j (φ x) i := by
  by_cases h : i=3 <;> simp [seed,h,horner_map]

private theorem mix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p q : Fin 4 → R) : φ (mix p q)=mix (φ ∘ p) (φ ∘ q) := by simp [mix]

private theorem tan_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin 4 → R) (b : R) (i : Fin 4) :
    φ (tan p b i)=tan (φ ∘ p) (φ b) i := by
  fin_cases i <;> simp [tan,mix,Function.comp_def,map_ofNat]

private theorem rvec_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    φ ∘ rvec x=rvec (φ x) := by funext i; fin_cases i <;> simp [rvec,map_ofNat]

theorem first_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (j : Fin 14) (x : R) :
    φ ∘ first j x=first j (φ x) := by
  have hs (j' : ℕ) (x' : R) : φ ∘ seed j' x'=seed j' (φ x') := funext (seed_map φ j' x')
  have ht (p : Fin 4 → R) (b : R) : φ ∘ tan p b=tan (φ ∘ p) (φ b) :=
    funext (tan_map φ p b)
  by_cases h6 : seedIndex j=6
  · have hz : seedIndex j≠0 := by omega
    simp only [first,if_pos h6,if_neg hz]
    by_cases hj : j=8
    · subst j
      funext i
      fin_cases i <;> simp [mix,seed_map,Function.comp_def]
    · funext i
      fin_cases i <;> simp [hj,mix,seed_map,Function.comp_def]
  · by_cases hz : seedIndex j=0 <;> by_cases h2 : tangents j=2 <;> by_cases h1 : tangents j=1
    all_goals simp [first,h6,hz,h2,h1,ht,hs,rvec_map,map_ofNat]

/-- Reduction at one of the 14 certified points proves that this
integer polynomial resultant is nonzero. -/
theorem nonzero_resultant (j : Fin 14) (i : Fin 3) :
    let p := first j (X:ℤ[X])
    let f := positiveDegreeForm p (omitZero j) i.castSucc
    let g := positiveDegreeForm p (omitZero j) 3
    f.resultant g 18 18≠0 := by
  intro p f g h
  let φ := eval₂RingHom (Int.castRingHom F) (parameter j)
  have pmap : (fun i => φ (p i))=point j := by
    apply _root_.funext
    intro z
    have e := congrFun (first_map φ j (X:ℤ[X])) z
    have e' : φ (X:ℤ[X])=parameter j := by simp [φ]
    rw [e'] at e
    exact e.trans (exact_center j z)
  have h' := congrArg φ h
  change φ (Polynomial.resultant f g 18 18)=φ 0 at h'
  rw [←resultant_map_map,map_zero] at h'
  change ((positiveDegreeForm p (omitZero j) i.castSucc).map φ).resultant
      ((positiveDegreeForm p (omitZero j) 3).map φ) 18 18=0 at h'
  rw [form_map,form_map,pmap] at h'
  apply resultant_ne_zero _ _ (coprime j i)
  simpa only [full_degree] using h'

#print axioms nonzero_resultant

end ThreeCubesResearch.UniformProjection

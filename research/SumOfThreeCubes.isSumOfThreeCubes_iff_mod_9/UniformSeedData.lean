import UniformActualCurve
import UniformRichmondValues
import UniformRichmondSupport

/-! The data from the selected first path. Its only distinguished
finite place is 3; all other places use the same Richmond curve. -/
namespace ThreeCubesResearch.UniformAssembly
open CubicPath UniformProjection UniformFirstPath UniformEndpoints UniformRichmond
open UniformPrimeProgressions UniformFiberBezout

def B {R : Type*} [CommRing R] (j : Fin 14) (d k s : R) := rho (omitZero j) (curve d k s 1)
def X {R : Type*} [CommRing R] (j : Fin 14) (l d k s : R) :=
  scale l (UniformEndpoints.refl (axis j) (B j d k s))
def firstFactor {R : Type*} [CommRing R] (j : Fin 14) (a d k s : R) := a*pair (axis j) (B j d k s)
def secondFactor {R : Type*} [CommRing R] (b s : R) := b*s^18

def badSupport (special : Bool) (k s : ℤ) : ℕ :=
  (((if special then 3 else 1)*s*UniformRichmond.H k s : ℤ)).natAbs

def ThreePlace (n e : ℤ) (j : Fin 14) (d k a b l : ℤ) (Y : Point ℤ) (g : ℕ)
    (special : Bool) (s : ℤ) : Prop :=
  let Q := X j l d k s
  let f := firstFactor j a d k s
  let z := secondFactor b s
  let T := badSupport special k s
  (3∣T ∧ ¬(3:ℤ)∣f ∧ ¬3∣Y 3 ∧ (∃ i : Fin 3, ¬3∣Y i.castSucc) ∧
    Admits n Y g (f*e) (g*9)) ∨
  (¬3∣T ∧ ¬(3:ℤ)∣z ∧ ¬3∣Q 3 ∧ (∃ i : Fin 3, ¬3∣Q i.castSucc) ∧
    Admits n Q g (z*e) (g*9))

structure SeedData (n e : ℤ) where
  j : Fin 14
  v : ℤ
  d : ℤ
  k : ℤ
  a : ℤ
  b : ℤ
  l : ℤ
  Y : Point ℤ
  g : ℕ
  special : Bool
  atNine : ZMod 9
  v_ne : v≠0
  d_ne : d≠0
  k_ne : k≠0
  a_ne : a≠0
  b_ne : b≠0
  l_ne : l≠0
  Y_ne : Y 3≠0
  identity : n*d^3=9*k
  left_factor : a*l= -(initialScale j)^2
  right_factor : scale b Y=scale (pair (other (omitZero j)) (actual n j v))
    (UniformEndpoints.refl (other (omitZero j)) (actual n j v))
  away : ∀ p : ℕ, p.Prime → p≠3 → ¬(p:ℤ)∣d ∧ ¬(p:ℤ)∣b ∧ ¬(p:ℤ)∣l
  divisor : g=1 ∨ g=3
  three : ∀ s : ℤ, (s:ZMod 9)=atNine → ThreePlace n e j d k a b l Y g special s

theorem reflD {R : Type*} (i : Fin 3) (p : Point R) : UniformEndpoints.refl i p 3=p 3 := by
  fin_cases i <;> rfl

theorem rhoD {R : Type*} (o : Bool) (p : Point R) : rho o p 3=p 3 := by cases o <;> rfl

theorem BD {R : Type*} [CommRing R] (j : Fin 14) (d k s : R) :
    B j d k s 3=d*s^2*UniformRichmond.H k s := by
  rw [B,rhoD]
  simp [curve,UniformRichmond.H]

theorem XD {R : Type*} [CommRing R] (j : Fin 14) (l d k s : R) :
    X j l d k s 3=l*(d*s^2*UniformRichmond.H k s) := by
  change l*(UniformEndpoints.refl _ _ 3)=_
  rw [reflD,BD]

theorem map_B {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (j : Fin 14) (d k s : R) :
    φ ∘ B j d k s=B j (φ d) (φ k) (φ s) := by
  have hp {P : Point R} (o : Bool) : φ ∘ rho o P=rho o (φ ∘ P) := by
    cases o <;> funext i <;> fin_cases i <;> rfl
  simp only [B,hp,map_curve,map_one]

theorem map_X {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (j : Fin 14) (l d k s : R) :
    φ ∘ X j l d k s=X j (φ l) (φ d) (φ k) (φ s) := by
  have hr (i : Fin 3) (p : Point R) : φ ∘ UniformEndpoints.refl i p=UniformEndpoints.refl i (φ ∘ p) := by
    fin_cases i <;> funext t <;> fin_cases t <;> rfl
  have hs (x : R) (p : Point R) : φ ∘ scale x p=scale (φ x) (φ ∘ p) := by
    funext t; simp [Function.comp_def,scale]
  simp only [X,hs,hr,map_B]

theorem map_factor {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (j : Fin 14) (a d k s : R) :
    φ (firstFactor j a d k s)=firstFactor j (φ a) (φ d) (φ k) (φ s) := by
  have h (i : Fin 3) (p : Point R) : φ (pair i p)=pair i (φ ∘ p) := by
    fin_cases i <;> simp [pair,Function.comp_def]
  simp only [firstFactor,map_mul,h,map_B]

theorem values {R : Type*} [CommRing R] {n z : R} (j : Fin 14) (l d k s : R)
    (h : Value n (scale l (curve d k s 1)) z) : Value n (X j l d k s) z := by
  have perm (c : R) (p : Point R) (o : Bool) : rho o (scale c p)=scale c (rho o p) := by
    cases o <;> funext i <;> fin_cases i <;> rfl
  have reflect (c : R) (p : Point R) (i : Fin 3) : UniformEndpoints.refl i (scale c p)=scale c (UniformEndpoints.refl i p) := by
    fin_cases i <;> funext t <;> fin_cases t <;> rfl
  simpa only [perm,reflect,X,B] using refl_value (axis j) (rho_value (omitZero j) h)

end ThreeCubesResearch.UniformAssembly

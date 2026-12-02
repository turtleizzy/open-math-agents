import UniformFiberProjection
import CubicPath

/-! Integral models of the fourteen first curves over every integer target.
Rescaling the last coordinate over a cubic-root extension gives the fixed
unit-surface model used by the geometric certificates. -/
namespace ThreeCubesResearch.UniformFirstPath
open CubicPath UniformProjection UniformFiberBezout

def seedAt {R : Type*} [CommRing R] (n : R) (j : ℕ) (t : R) (i : Fin 4) : R :=
  (coeffs j i).foldl (fun (a : R) (c : ℤ) => a*(n*t^3)+(c:R)) 0*(if i=3 then t else 1)

def richAt {R : Type*} [CommRing R] (n t : R) : Point R :=
  let w := n*t^3
  ![1+27*w^3,9*w-1-27*w^3,9*w-27*w^2,3*t-9*t*w+27*t*w^2]

def tanAt {R : Type*} [CommRing R] (n : R) (p : Point R) (b : R) (i : Fin 4) : R :=
  let u : Point R := ![-b*p 1^2-p 2^2,b*p 0^2,p 0^2,0]
  CubicPath.mix n u u*p i-3*CubicPath.mix n u p*u i

def actual {R : Type*} [CommRing R] (n : R) (j : Fin 14) (x : R) : Point R :=
  let k := seedIndex j
  let u := if k=0 then richAt n x else seedAt n k x
  let v := seedAt n k ((chordScale j:R)*x)
  let q : Point R := if j=8 then ![v 1,v 2,v 0,v 3] else ![v 0,v 2,v 1,v 3]
  if k=6 then CubicPath.chord n u q
  else if tangents j=2 then tanAt n (tanAt n u 1) 28
  else if tangents j=1 then tanAt n u 1 else u

/-- Signed scale at infinity, with reference coordinates
(0,1,-1,0) for family 6 and (1,-1,0,0) for all other rows. -/
def initialScale (j : Fin 14) : ℤ :=
  if seedIndex j=6 then actual (0:ℤ) j 0 1 else actual (0:ℤ) j 0 0

def initial (j : Fin 14) (s : ℤ) : Point ℤ :=
  if seedIndex j=6 then ![0,s,-s,0] else ![s,-s,0,0]

set_option maxRecDepth 50000 in
theorem initial_reference : ∀ (j : Fin 14) (i : Fin 4),
    actual (0:ℤ) j 0 i=initial j (initialScale j) i := by decide +kernel

set_option maxRecDepth 50000 in
theorem initial_nonzero : ∀ j : Fin 14, initialScale j≠0 := by decide +kernel

def twist {R : Type*} [CommRing R] (c : R) (p : Point R) : Point R :=
  ![p 0,p 1,p 2,c*p 3]

theorem twist_seed {R : Type*} [CommRing R] (c x : R) (j : ℕ) :
    twist c (seedAt (c^3) j x)=seed j (c*x) := by
  have eq : (c*x)^3=c^3*x^3 := mul_pow ..
  funext i
  fin_cases i <;> simp [twist,seedAt,seed,eq] <;> ring

theorem twist_rich {R : Type*} [CommRing R] (c x : R) :
    twist c (richAt (c^3) x)=rvec (c*x) := by
  funext i; fin_cases i <;> simp [twist,richAt,rvec] <;> ring

private theorem twist_mix {R : Type*} [CommRing R] (c : R) (p q : Point R) :
    UniformFiberBezout.mix (twist c p) (twist c q)=CubicPath.mix (c^3) p q := by
  simp [UniformFiberBezout.mix,CubicPath.mix,twist]; ring

theorem twist_tan {R : Type*} [CommRing R] (c b : R) (p : Point R) :
    twist c (tanAt (c^3) p b)=tan (twist c p) b := by
  funext i
  fin_cases i <;> simp [twist,tanAt,tan,UniformFiberBezout.mix,CubicPath.mix] <;> ring

private theorem twist_chord {R : Type*} [CommRing R] (c : R) (p q : Point R) :
    twist c (CubicPath.chord (c^3) p q)=
      fun i => UniformFiberBezout.mix (twist c q) (twist c p)*twist c p i -
        UniformFiberBezout.mix (twist c p) (twist c q)*twist c q i := by
  rw [twist_mix,twist_mix]
  funext i; fin_cases i <;> simp [CubicPath.chord,twist] <;> ring

theorem twist_actual {R : Type*} [CommRing R] (c x : R) (j : Fin 14) :
    twist c (actual (c^3) j x)=first j (c*x) := by
  by_cases h6 : seedIndex j=6
  · have hz : seedIndex j≠0 := by omega
    simp only [actual,first,if_pos h6,if_neg hz,twist_chord,twist_seed]
    have eq : c*((chordScale j:R)*x)=(chordScale j:R)*(c*x) := by ring
    let v := seedAt (c^3) (seedIndex j) ((chordScale j:R)*x)
    have hv : twist c v=seed (seedIndex j) ((chordScale j:R)*(c*x)) := (twist_seed ..).trans (by rw [eq])
    by_cases hh : j=8
    · rw [if_pos hh,if_pos hh,←hv]
      have perm : twist c ![v 1,v 2,v 0,v 3]= ![twist c v 1,twist c v 2,twist c v 0,twist c v 3] := by
        funext i; fin_cases i <;> rfl
      rw [perm]
    · rw [if_neg hh,if_neg hh,←hv]
      have perm : twist c ![v 0,v 2,v 1,v 3]= ![twist c v 0,twist c v 2,twist c v 1,twist c v 3] := by
        funext i; fin_cases i <;> rfl
      rw [perm]
  · by_cases h0 : seedIndex j=0 <;> by_cases h2 : tangents j=2 <;> by_cases h1 : tangents j=1
    all_goals simp [actual,first,h6,h0,h2,h1,twist_tan,twist_seed,twist_rich]

#print axioms twist_actual
end ThreeCubesResearch.UniformFirstPath

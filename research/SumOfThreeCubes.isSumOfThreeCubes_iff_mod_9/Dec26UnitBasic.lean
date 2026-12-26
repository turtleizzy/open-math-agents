import Dec26UnitCover
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! A fixed multiple in the additive span of cubes of units.
The two edge assumptions are supplied by quadratic characters on a
single Galois element in the number field application. -/

namespace ThreeCubesResearch.UnitCubes
variable {R : Type*} [CommRing R]

def T (s : R) := s^3-3*s

def FromUnit (s : R) : Prop := ∃ a b : R, a*b=1 ∧ a+b=s

theorem of_unit {s : R} {I : AddSubgroup R} (hI : ∀ u : R, IsUnit u → u^3 ∈ I)
    (h : FromUnit s) : T s ∈ I := by
  obtain ⟨a,b,hab,rfl⟩ := h
  have hu : IsUnit a := ⟨⟨a,b,hab,(mul_comm b a).trans hab⟩,rfl⟩
  have hv : IsUnit b := ⟨⟨b,a,(mul_comm b a).trans hab,hab⟩,rfl⟩
  have e : T (a+b) = a^3+b^3 := by
    unfold T
    linear_combination 3*(a+b)*hab
  rw [e]
  exact I.add_mem (hI a hu) (hI b hv)

private theorem times (I : AddSubgroup R) (k : ℤ) {x : R} (hx : x ∈ I) :
    (k:R)*x ∈ I := by
  simpa only [zsmul_eq_mul] using I.zsmul_mem hx k

private theorem constants {I : AddSubgroup R} (h : (1:R) ∈ I) (k : ℤ) : (k:R) ∈ I := by
  simpa using times I k h

private theorem together {I : AddSubgroup R} (h : (1:R) ∈ I)
    (k a b c d : ℤ) {u v w z : R} (hu : u ∈ I) (hv : v ∈ I)
    (hw : w ∈ I) (hz : z ∈ I) {r : R}
    (e : r = (k:R) + a*u + b*v + c*w + d*z) : r ∈ I := by
  rw [e]
  exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (constants h k) (times I a hu))
    (times I b hv)) (times I c hw)) (times I d hz)

set_option maxHeartbeats 1100000 in
theorem from_hits {I : AddSubgroup R} (h : (1:R) ∈ I) (b : R)
    (c : ℕ → Bool)
    (e : ∀ i, i ≤ 5 → c i = c (i+1) → T (2*(b+2*(i:R)+1)) ∈ I)
    (f : ∀ i, i ≤ 4 → c i = c (i+2) → T (b+2*(i:R)+2) ∈ I)
    (hit : Hit (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)) : 2304*b ∈ I := by
  rcases hit with
    ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2,h3⟩ |
    ⟨h0,h1,h2,h3⟩ |
    ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2,h3⟩ |
    ⟨h0,h1,h2,h3⟩ |
    ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2⟩ |
    ⟨h0,h1,h2,h3⟩ |
    ⟨h0,h1,h2,h3⟩ |
    ⟨h0,h1,h2,h3⟩ |
    ⟨h0,h1,h2⟩
  · refine together h (-11520) 3 (-6) 3 0
      (e 0 (by decide) h0) (e 2 (by decide) h1)
      (e 4 (by decide) h2) h ?_
    norm_num [T]
    ring
  · refine together h (21888) 18 (-62) 512 (-20)
      (e 0 (by decide) h0) (e 2 (by decide) h1)
      (f 3 (by decide) h2) (e 5 (by decide) h3) ?_
    norm_num [T]
    ring
  · refine together h (37824) 34 (-768) 83 (-21)
      (e 0 (by decide) h0) (f 1 (by decide) h1)
      (e 3 (by decide) h2) (e 5 (by decide) h3) ?_
    norm_num [T]
    ring
  · refine together h (-8448) 8 (-12) 4 0
      (e 0 (by decide) h0) (e 1 (by decide) h1)
      (e 3 (by decide) h2) h ?_
    norm_num [T]
    ring
  · refine together h (-14160) 32 (-32) (-2) 2
      (f 0 (by decide) h0) (f 1 (by decide) h1)
      (e 3 (by decide) h2) (e 5 (by decide) h3) ?_
    norm_num [T]
    ring
  · refine together h (-13488) 2 (-2) (-32) 32
      (e 0 (by decide) h0) (e 2 (by decide) h1)
      (f 3 (by decide) h2) (f 4 (by decide) h3) ?_
    norm_num [T]
    ring
  · refine together h (-15360) 16 (-64) 48 0
      (f 0 (by decide) h0) (f 3 (by decide) h1)
      (f 4 (by decide) h2) h ?_
    norm_num [T]
    ring
  · refine together h (-12288) 48 (-64) 16 0
      (f 0 (by decide) h0) (f 1 (by decide) h1)
      (f 4 (by decide) h2) h ?_
    norm_num [T]
    ring
  · refine together h (71736) 30 (-1584) 1840 (-62)
      (e 0 (by decide) h0) (f 2 (by decide) h1)
      (f 3 (by decide) h2) (e 5 (by decide) h3) ?_
    norm_num [T]
    ring
  · refine together h (5328) 160 (-52) 352 (-12)
      (f 0 (by decide) h0) (e 2 (by decide) h1)
      (f 3 (by decide) h2) (e 5 (by decide) h3) ?_
    norm_num [T]
    ring
  · refine together h (84) 57 (-1188) 103 (-92)
      (e 0 (by decide) h0) (f 0 (by decide) h1)
      (e 1 (by decide) h2) (f 2 (by decide) h3) ?_
    norm_num [T]
    ring
  · refine together h (-10752) 64 (-96) 32 0
      (f 0 (by decide) h0) (f 1 (by decide) h1)
      (f 3 (by decide) h2) h ?_
    norm_num [T]
    ring

end ThreeCubesResearch.UnitCubes

import Dec30NXStepCount

/-! An upper estimate for the number of nonsquares of a polynomial over a prime field. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {p : ℕ} [hp : Fact p.Prime] {a b t d : ℕ}

abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

noncomputable def emb (p : ℕ) [Fact p.Prime] := algebraMap (ZMod p) (Closure p)

def OddRoot (f : (ZMod p)[X]) : Prop :=
  ∃ z : Closure p, Odd (rootMultiplicity z (f.map (emb p)))

noncomputable def minus (f : (ZMod p)[X]) :=
  Finset.univ.filter (fun x => quadraticChar (ZMod p) (f.eval x)= -1)

theorem minus_bound (q : p≠2) (v : 2*a+d<p) (r : t*(a+b+t*d+1)<2*a*b) (l : t≤p)
    (f : (ZMod p)[X]) (w : f.natDegree≤d) (j : OddRoot f) :
    (minus f).card * t ≤ a+p*b+(p/2)*d := by
  classical
  obtain ⟨z,m⟩ := j
  have u : 2*(p/2)+1=p := by
    rcases hp.out.eq_two_or_odd with i|i
    · exact (q i).elim
    omega
  let s := (minus f).image (emb p)
  have h : s.card=(minus f).card := Finset.card_image_of_injective _ (emb p).injective
  rw [←h]
  apply count u v r l hp.out (f.map (emb p)) (natDegree_map_le.trans w) z m (-1)
  intro y i
  obtain ⟨x,b,rfl⟩ := Finset.mem_image.mp i
  have k := (Finset.mem_filter.mp b).2
  have e := quadraticChar_eq_pow_of_char_ne_two'
    (F:=ZMod p) (by simpa [ZMod.ringChar_zmod_n] using q) (f.eval x)
  rw [k,ZMod.card,Int.cast_neg,Int.cast_one] at e
  rw [eval_map_apply]
  refine ⟨by rw [←map_pow,ZMod.pow_card],by rw [←map_pow,←e,map_neg,map_one],?_⟩
  intro h
  have y := (emb p).injective (h.trans (map_zero _).symm)
  rw [y,quadraticChar_zero] at k
  omega

#print axioms minus_bound

end Step

end ThreeCubesResearch.NX

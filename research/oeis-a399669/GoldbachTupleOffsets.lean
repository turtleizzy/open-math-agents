import Mathlib

namespace A399669.TupleSieve
open Finset

def tripleOffsets (E h : ℕ) : Finset ℕ := {0,E-h,E}
def quadOffsets (E h : ℕ) : Finset ℕ := insert h (tripleOffsets E h)

/-- Every difference of two distinct quadruple offsets divides this product.
The factor six also removes the primes too small for a dimension-four sieve. -/
def badModulus (E h : ℕ) := 6*h*E*(E-h)*(E-2*h)

lemma offsets_cards {E h : ℕ} (hh : 0<h) (hE : 2*h<E) :
    (tripleOffsets E h).card=3 ∧ (quadOffsets E h).card=4 := by
  have h0 : 0∉({E-h,E} : Finset ℕ) := by simp;omega
  have he : E-h≠E := by omega
  simp [quadOffsets,tripleOffsets,card_insert_of_notMem,he,h0,show h≠0 by omega,
    show h≠E-h by omega,show h≠E by omega]

lemma modulus_pos {E h : ℕ} (hh : 0<h) (hE : 2*h<E) : 0<badModulus E h := by
  unfold badModulus
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh) (by omega)) (by omega)) (by omega)

lemma modulus_bound {E h : ℕ} (hE : 6≤E) (hh : h≤E) : badModulus E h ≤ E^8 := by
  calc
    badModulus E h ≤ E*E*E*E*E := by
      unfold badModulus
      gcongr <;> omega
    _ = E^5 := by ring
    _ ≤ E^8 := Nat.pow_le_pow_right (by omega) (by decide)

theorem offsets_separate {E h p : ℕ} (hh : 0<h) (hE : 2*h<E) (hp : p.Prime) (hd : ¬p∣badModulus E h) :
    4<p ∧ Set.InjOn (fun t : ℕ => (t:ZMod p)) (quadOffsets E h : Set ℕ) := by
  simp only [badModulus,hp.dvd_mul,not_or] at hd
  have hp4 : 4<p := by
    have hm := hd.1.1.1.1
    have := hp.two_le
    by_contra! hu
    interval_cases p <;> norm_num at *
  refine ⟨hp4,?_⟩
  have sep {a b : ℕ} (hab : a≤b) (hn : ¬p∣b-a) : (a:ZMod p)≠(b:ZMod p) := by
    intro he
    exact hn ((Nat.modEq_iff_dvd' hab).1 ((ZMod.natCast_eq_natCast_iff ..).1 he))
  have h1 : ((0:ℕ):ZMod p)≠(h:ZMod p) := sep (by omega) (by simpa using hd.1.1.1.2)
  have h2 : ((0:ℕ):ZMod p)≠((E-h:ℕ):ZMod p) := sep (by omega) (by simpa using hd.1.2)
  have h3 : ((0:ℕ):ZMod p)≠(E:ZMod p) := sep (by omega) (by simpa using hd.1.1.2)
  have h4 : (h:ZMod p)≠((E-h:ℕ):ZMod p) := sep (by omega) (by rw [show E-h-h=E-2*h by omega];exact hd.2)
  have h5 : (h:ZMod p)≠(E:ZMod p) := sep (by omega) hd.1.2
  have h6 : ((E-h:ℕ):ZMod p)≠(E:ZMod p) := sep (by omega) (by rw [show E-(E-h)=h by omega];exact hd.1.1.1.2)
  intro a ha b hb he
  simp only [quadOffsets,tripleOffsets,mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;> first | rfl | exact (by tauto : False).elim

end A399669.TupleSieve
#print axioms A399669.TupleSieve.offsets_separate

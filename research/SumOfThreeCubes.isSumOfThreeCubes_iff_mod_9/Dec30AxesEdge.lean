import Dec30AxesRecord

/-! The common modulus gives a single interpolation curve for both ends of an edge. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P X Y Z : ℕ}

theorem Span.lift (s : Span p ℓ X Y) (f : Fixed n D A E T) (yp : 0< Y)
    {d : Sample} (h : Recorded A (atPower T E b Y) E P b Y d) :
    Tag A (atPower T E b X) (X^(depth b)) d :=
  h.tag.lower (pow_dvd_pow_of_dvd s.sub _) (at_common f s.pos yp s.sub)

theorem Span.small (s : Span p ℓ X Y) (u : p*ℓ≤ P) {d : Sample}
    (r : Room (P:ℤ) P b E X) (h : Recorded A W E P b Y d) :
    Small b X (Ladder.scaled (P:ℤ) d) := by
  apply h.within r
  rw [mul_comm]
  exact s.top.trans (Nat.mul_le_mul_right X u)

theorem edge_overlap (pb : 0< b) (f : Fixed n D A E T) (u : p*ℓ≤ P)
    (k : 0< P) (r : Room (P:ℤ) P b E X)
    (h : Den A (atPower T E b X) (X^(depth b)) P)
    (a : Span p ℓ X Y) (c : Span p ℓ X Z) (yp : 0< Y) (zp : 0< Z)
    {g j : Slots (order b) → Sample}
    (v : ∀ i, Recorded A (atPower T E b Y) E P b Y (g i))
    (t : ∀ i, Recorded A (atPower T E b Z) E P b Z (j i)) :
    Overlap (order b) g j := by
  let W := atPower T E b X
  obtain ⟨w,hw⟩ := h.ref
  let L := Sum.elim g j
  have nz (i) : (L i).x≠0 := by
    intro z
    have dv : (P:ℤ)∣(L i).x := by rw [z];exact dvd_zero _
    cases i with
    | inl i => exact (v i).unit dv
    | inr i => exact (t i).unit dv
  have along (i) : Along ((X:ℤ)^(depth b)) (w*slope A W 2) (coeff A 0*w*W 0^2)
      (Ladder.scaled (P:ℤ) (L i)) := by
    rw [←Nat.cast_pow]
    apply uniform hw
    cases i with
    | inl i => exact a.lift f yp (v i)
    | inr i => exact c.lift f zp (t i)
  have small (i) : Small b X (Ladder.scaled (P:ℤ) (L i)) := by
    cases i with
    | inl i => exact a.small u r (v i)
    | inr i => exact c.small u r (t i)
  obtain ⟨R,s⟩ := interpolate pb r.fac (by positivity : (P:ℤ)≠0) L nz along small
  exact ⟨R,fun i => s (.inl i),fun i => s (.inr i)⟩

#print axioms edge_overlap

end ThreeCubesResearch.Axes

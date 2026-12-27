import Dec27ReciprocalEnumeration

/-! The divisor test is complete for the given order element in the reciprocal construction. -/
namespace ThreeCubesResearch.ReciprocalPlane.Compression

def Match (d r s t : ℤ) : Prop := ∃ w b e l : ℤ,
  twists d t s w b e l ∧ w≠0 ∧ l≠0 ∧
  l*H t s d ∣ x t b s e (U d r 1 t s) (V r 1 t s) ∧
  w*H t s d ∣ z t b s e d (U d r 1 t s) (V r 1 t s)

variable {d r s t p q f w : ℤ}

theorem Match.capture (h : Match d r s t) (hs : s≠0) (ht : t≠0) (hh : H t s d≠0) :
    ∃ i j a b : ℤ, IsCoprime i j ∧ test d r s t i j a b := by
  obtain ⟨W,B,E,L,⟨ha,hb⟩,hw,hl,⟨X,hx⟩,⟨Z,hz⟩⟩ := h
  apply test.reduce (p:=t*E-B*s) (q:=L*H t s d) (f:=s*B*H t s d) (w:=s*W*t*H t s d)
  refine ⟨mul_ne_zero hl hh,mul_ne_zero (mul_ne_zero (mul_ne_zero hs hw) ht) hh,
    ?_,?_,⟨X,?_⟩,⟨Z,?_⟩⟩
  · have hminor : (t*E)^3-(B*s)^3=d*L^3*H t s d := by
      unfold H
      linear_combination t^3*hb-s^3*ha
    unfold K J
    linear_combination H t s d ^ 2*hminor
  · linear_combination (s*H t s d)^3*ha
  · unfold x U V H at hx
    unfold left U H
    linear_combination hx
  · unfold z U V H at hz
    unfold right U H
    linear_combination s*t*hz

theorem test.toMatch (h : test d r s t p q f w) (hs : s≠0) (ht : t≠0) :
    Match d r s t := by
  obtain ⟨hq,hw,hk,he,⟨X,hx⟩,⟨Z,hz⟩⟩ := h
  refine ⟨w,t*f,s*(f+p*H t s d),s*t*q,⟨?_,?_⟩,hw,
    mul_ne_zero (mul_ne_zero hs ht) hq,⟨X,?_⟩,⟨Z,?_⟩⟩
  · linear_combination t^3*he
  · unfold K J H at hk
    unfold H
    linear_combination s^3*(he + (d*t^3-s^3)*hk)
  · unfold x U V H
    unfold left U at hx
    linear_combination s*t*(d*t^3-s^3)*hx
  · unfold z U V H
    unfold right U at hz
    linear_combination (d*t^3-s^3)*hz

theorem equivalent (hs : s≠0) (ht : t≠0) (hh : H t s d≠0) :
    Match d r s t ↔ ∃ i j a b : ℤ, IsCoprime i j ∧ test d r s t i j a b := by
  constructor
  · exact fun h => h.capture hs ht hh
  · rintro ⟨_,_,_,_,_,h⟩
    exact h.toMatch hs ht

#print axioms equivalent
end ThreeCubesResearch.ReciprocalPlane.Compression

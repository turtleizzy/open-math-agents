import Dec30AxesLaw

/-! Choose a family of samples at every good site using uniform thresholds. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P X Y N : ℕ} {d : Sample}

/-- All constants in a fixed interval of scales have been absorbed. -/
structure Regular (A : Vec) (T : ℕ → Vec) (E b P X : ℕ) : Prop where
  den : Den A (atPower T E b X) (X^(depth b)) P
  size : Room (P:ℤ) P b E X
  points : Excellent A T E b X →
    ∃ f : Slots (order b) → Sample, Distinct f ∧ ∀ i, Recorded A (atPower T E b X) E P b X (f i)

theorem regular (f : Fixed n D A E T) (w : Twin D A E p ℓ) (l : Frozen b D A T)
    (pb : 0< b) (a : 4*(p*ℓ)≤ P)
    (o : ∀ Y : ℕ, P< Y → Smooth p ℓ Y → Den A (atPower T E b Y) (Y^(depth b)) P) :
    ∃ N : ℕ, ∀ X : ℕ, N≤ X → Smooth p ℓ X → Regular A T E b P X := by
  let C := Ladder.width (order b) P
  have cp : 1≤ C := width_pos ..
  let K := 3+(1+2*(E:ℤ))*C
  have kp : 0≤ K := by unfold K;positivity
  have hk : 0≤(1+2*(E:ℤ))*C := by positivity
  have t : Enough E K C := ⟨cp,by unfold K;omega,
    by unfold K;omega⟩
  obtain ⟨J,h⟩ := room_late (P:ℤ) P b E
  obtain ⟨L,r⟩ := late f w l pb kp
  refine ⟨P+J+L+1,fun X z s => ?_⟩
  obtain ⟨c,u⟩ := r _ (by omega) s
  have d := o X (by omega) s
  exact ⟨d,h X (by omega),fun e => samples w pb (by omega) f.pos s a e d c u t⟩

def Packet (A : Vec) (T : ℕ → Vec) (E b P X : ℕ) (F : Slots (order b) → Sample) :=
  Distinct F ∧ ∀ i, Recorded A (atPower T E b X) E P b X (F i)

theorem groups {G : Site → Prop}
    (h : ∀ x, G x → ∃ F, Packet A T E b P (scale p ℓ x) F) :
    ∃ F : Site → Slots (order b) → Sample, ∀ x, G x → Packet A T E b P (scale p ℓ x) (F x) := by
  let : Nonempty (Slots (order b) → Sample) := ⟨fun _ => ⟨0,0,0,0⟩⟩
  choose! F e using h
  exact ⟨F,e⟩

#print axioms regular
#print axioms groups

end ThreeCubesResearch.Axes

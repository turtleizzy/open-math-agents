import Dec30LadderRefuse

/-! Balancedness supplies primitive families at all sufficiently large powers of the chosen prime. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Block Switch

/-- Balancedness only involves the two gradient differences in the original row.
We sample a fixed arithmetic progression of exponents. -/
def Balanced (A : Vec) (T : ℕ → Vec) (p b : ℕ) :=
  ∃ N : ℕ, ∀ h : ℕ, N≤ h →
    let X := p^h
    let B := X^(depth b)
    Nonempty (Frame A (T B) p B ((X:ℤ)^(side b)))

def atPower (T : ℕ → Vec) (E b X : ℕ) := T (multipleAt E (X^(depth b)))

variable {n D : ℤ} {A : Vec} {E p b X B : ℕ} {T : ℕ → Vec}

theorem Frame.move {R : ℤ} (f : Fixed n D A E T) (bp : 0< B)
    (F : Frame A (T B) p B R) :
    Nonempty (Frame A (T (multipleAt E B)) p B R) := by
  have w : 0< multipleAt E B := by unfold multipleAt;positivity
  have v : B∣multipleAt E B := dvd_mul_left _ _
  exact ⟨⟨F.x,F.y,F.u,F.v,
    Lattice.down f bp bp w F.first (dvd_refl B) (dvd_refl B) v,
    Lattice.down f bp bp w F.next (dvd_refl B) (dvd_refl B) v,
    F.det,F.unit,F.bounds⟩⟩

theorem late_test (f : Fixed n D A E T) (bad : Bad D A E p) (w : Frozen b D A T)
    (pb : 0< b) (K : ℤ) (k : 0≤ K) :
    ∃ N : ℕ, ∀ h : ℕ, N≤ h →
      let X := p^h
      let W := atPower T E b X
      Contact n D A W (X^(depth b)) ∧ Unavailable b A W E X K := by
  obtain ⟨L,j⟩ := tangent f bad w
  obtain ⟨M,i⟩ := exclusion f bad w pb K k
  refine ⟨L+M,fun h s => ?_⟩
  have l := Nat.lt_pow_self (n:=h) bad.prime.one_lt
  have a : 0< p^h := by omega
  have bp : 0<(p^h)^(depth b) := by positivity
  have le : p^h≤(p^h)^(depth b) :=
    (pow_one (p^h)).symm.le.trans (pow_le_pow_right₀ a (scale_eqs pb).1)
  have e : (p^h)^(depth b)=p^(h*depth b) := (pow_mul ..).symm
  have c := j _ (by omega) _ e
  exact ⟨c,i _ (by omega) _ e (multipleAt E _) (by unfold multipleAt;positivity)
    (dvd_mul_left _ _) c⟩

theorem late_record (f : Fixed n D A E T) (bad : Bad D A E p) (w : Frozen b D A T)
    (pb : 0< b) (wide : Balanced A T p b) :
    ∃ N : ℕ, ∀ h : ℕ, N≤ h →
      let X := p^h
      Room (coeff A 0) p b E X ∧
      ∃ F : Slots (order b) → Sample, Distinct F ∧
        ∀ i, Recorded A (atPower T E b X) E p b X (F i) := by
  obtain ⟨M,fw⟩ := wide
  obtain ⟨L,rm⟩ := room_late (coeff A 0) p b E
  let K := 3+(1+2*(E:ℤ))*width (order b) p
  have en : Enough E K (width (order b) p) := by
    have := width_pos (order b) p
    have hn : 0≤(1+2*(E:ℤ))*width (order b) p := by positivity
    exact ⟨this,by unfold K;omega,by unfold K;omega⟩
  obtain ⟨J,ht⟩ := late_test f bad w pb K (by have := en.lo;omega)
  refine ⟨M+L+J,fun h s => ?_⟩
  have l := Nat.lt_pow_self (n:=h) bad.prime.one_lt
  have a : 0< p^h := by omega
  obtain ⟨F⟩ := fw h (by omega)
  obtain ⟨c,r⟩ := ht h (by omega)
  obtain ⟨V⟩ := Frame.move f (by positivity) F
  exact ⟨rm _ (by omega),record bad.prime (pow_mul p h (depth b)).symm pb f.pos a r en c V⟩

#print axioms late_record

end ThreeCubesResearch.Ladder

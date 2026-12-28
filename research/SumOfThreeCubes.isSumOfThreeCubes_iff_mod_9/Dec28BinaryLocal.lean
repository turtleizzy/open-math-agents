import Dec28BinaryMark

/-! Lift the cubic roots at the primes of the modulus and at three. -/
namespace ThreeCubesResearch.BinaryRoot

variable {p : ℕ} [Fact p.Prime] {q r l a : ℤ}

def Local (p : ℕ) [Fact p.Prime] (a : ℤ) : Prop :=
  (a:ZMod p)≠0 ∧ ∃ w : ℤ_[p], w^3=a

theorem local_unit (hp : p≠3) (u : ZMod p) (hu : u≠0) (h : (a:ZMod p)=u^3) :
    Local p a := by
  have h3 : (3:ZMod p)≠0 := by
    simpa using (ResidualPadic.prime_ne_zero Nat.prime_three hp)
  have e : (1:ZMod p)*(u.val:ZMod p)^3+((-a:ℤ):ZMod p)=0 := by simp [h]
  obtain ⟨w,hw⟩ := ResidualPadic.simple (p:=p) 1 (-a) u.val (by simpa using e)
    (by simpa using mul_ne_zero h3 (pow_ne_zero 2 hu))
  refine ⟨by rw [h];exact pow_ne_zero _ hu,w,?_⟩
  push_cast at hw
  linear_combination hw

theorem local_nine (u : ℤ) (hu : ¬3∣u) (h : a ≡ u^3 [ZMOD 9]) : Local 3 a := by
  have eu : (u:ZMod 3)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hu
  have v : (a:ZMod 3)=(u:ZMod 3)^3 := by
    have g : a ≡ u^3 [ZMOD (3:ℕ)] := h.of_dvd (by decide)
    simpa using (ZMod.intCast_eq_intCast_iff ..).mpr g
  refine ⟨v ▸ pow_ne_zero 3 eu,?_⟩
  have hd : 3∣u^2-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact (by decide : ∀ x : ZMod 3, x≠0 → x^2-1=0) u eu
  obtain ⟨m,hm⟩ := hd
  obtain ⟨e,he⟩ := h.symm.dvd
  apply PairSumFibers.three_lift a (u+3*e) (by omega)
  refine ⟨e*m+u*e^2+e^3,?_⟩
  linear_combination 9*e*hm-he

theorem local_mark (hp : p≠3) (m : Mark q r p) (hl : (l:ZMod p)=0) :
    Local p (rem q r l) := by
  have e : (rem q r l : ZMod p)=(r:ZMod p)^3-3*q*r^2+5*q^3 := by
    simp [rem,binary,hl]
  by_cases hq : (q:ZMod p)=0
  · exact local_unit hp r m.1 (by rw [e];simp [hq])
  rcases m.2.resolve_left hq with eq|⟨eq,h5⟩
  · exact local_unit hp q hq (by rw [e,eq];ring)
  have b : (5:ZMod p)≠0 := by
    simpa using (ResidualPadic.prime_ne_zero (by decide : Nat.Prime 5) h5)
  apply local_unit hp (-5*r) (mul_ne_zero (neg_ne_zero.mpr b) m.1)
  rw [e,show (q:ZMod p)= -3*r by linear_combination eq]
  ring

end ThreeCubesResearch.BinaryRoot

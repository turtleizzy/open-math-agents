import Dec27IDTotalBinary

/-! Low-prime arithmetic for the total-preserving family. -/
namespace ThreeCubesResearch.ID.TotalDen

def slope {R : Type*} [CommRing R] (d s t : R) :=
  3*s^2-12*(d^2-1)*s*t+12*(d^4+1)*t^2

theorem seven : ∀ n : ZMod 7, ∃ s t : ZMod 7,
    levelForm 3 s t=n ∧ slope 3 s t≠0 := by decide +kernel

theorem three_unit (k : ℤ) : 9∣levelForm (3*k) 1 1-7 := by
  refine ⟨-486*k^6+108*k^4-6*k^2+2,?_⟩
  unfold levelForm
  ring

theorem three_once (k s t : ℤ) :
    27∣levelForm (3*k) (3*s) t-(9*s*t^2+6*t^3) := by
  refine ⟨-162*k^6*t^3+108*k^4*s*t^2-18*k^2*s^2*t+s^3+2*s^2*t+s*t^2,?_⟩
  unfold levelForm
  ring

theorem three_deep (k s : ℤ) :
    27∣levelForm (1+3*k) (3*s) 1-72*s := by
  refine ⟨-162*k^6-324*k^5+108*k^4*s-270*k^4+144*k^3*s-120*k^3-
    18*k^2*s^2+72*k^2*s-30*k^2-12*k*s^2+16*k*s-4*k+s^3,?_⟩
  unfold levelForm
  ring

theorem two_deep (k s : ℤ) :
    let d := 1+8*k
    ∃ h r : ℤ, d^6-1=16*h ∧
      4*(2*s)^3-12*(d^2-1)*(2*s)^2+12*(d^4+1)*(2*s)-3*(d^6-1)
        = 16*(2*r+3*s-3*h) := by
  dsimp only
  refine ⟨16384*k^6+12288*k^5+3840*k^4+640*k^3+60*k^2+3*k,
      3072*k^4*s+1536*k^3*s-96*k^2*s^2+288*k^2*s-24*k*s^2+24*k*s+s^3,
      by ring,by ring⟩

#print axioms seven
#print axioms three_unit
#print axioms three_once
#print axioms three_deep
#print axioms two_deep
end ThreeCubesResearch.ID.TotalDen

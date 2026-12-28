import Dec28BalanceBridge

/-! Two parity choices to make the denominator coprime to the numerator. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid CRSplit

variable {n k C D e : ℤ} {U : Vec ℤ}

def Prepared (n : ℤ) := ∃ (C D : ℤ) (U : Vec ℤ),
  Data n C D U ∧ C^2<W n C D

theorem Frame.prepare (f : Frame n k C D e)
    (hs : mul n U U = ⟨C,-D,0⟩)
    (ht : IsCoprime D C ∧ ∃ z : ℤ, D∣C+3*z^2) :
    Prepared n := by
  obtain ⟨cp,w,a⟩ := f.bounds
  exact ⟨C,D,U,⟨hs,cp,f.ratio.1,ht.1,a.ne',lt_of_le_of_lt (sq_nonneg C) w,ht.2⟩,w⟩

theorem prepare (big : 80*(|n| +2)<k) (sp : Split (k^3-n))
    (cp : IsCoprime (k^3-n) k) : Prepared n := by
  by_cases h : 2∣k
  · obtain ⟨u,rfl⟩ := h
    have f : Frame n (2*u) (4*u^4+4*n*u) ((2*u)^3-n) 4 :=
      ⟨by ring,by ring,by decide,big,sp,cp⟩
    apply f.prepare (U:=⟨-2*u^2,2*u,1⟩)
    · apply Vec.ext <;> simp only [mul] <;> ring
    exact f.reduce (by simpa using sp.two.pow_right (n:=2)) (2*u^2) (by ring)
  have f : Frame n k (k^4+8*n*k) (4*(k^3-n)) 1 :=
    ⟨by ring,by ring,by decide,big,sp,cp⟩
  apply f.prepare (U:=⟨-k^2,2*k,2⟩)
  · apply Vec.ext <;> simp only [mul] <;> ring
  have ck := Int.prime_two.coprime_iff_not_dvd.mpr h
  have ck4 : IsCoprime 4 (k^4) := by
    simpa using (ck.pow_right (n:=4)).pow_left (m:=2)
  have cc : IsCoprime 4 (k^4+8*n*k) := by
    apply ResidualTransfer.cop_mod ck4
    exact Int.modEq_iff_dvd.mpr ⟨2*n*k,by ring⟩
  exact four cc rfl (f.reduce ⟨0,1,by ring⟩ (k^2) (by ring))
    (by simpa using sp.two.pow_right (n:=2)) (k^2) ⟨k^4+2*n*k,by ring⟩

#print axioms prepare

end ThreeCubesResearch.CubicBalance

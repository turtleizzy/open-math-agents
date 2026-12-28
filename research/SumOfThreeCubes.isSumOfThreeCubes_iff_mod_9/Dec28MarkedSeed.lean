import Dec28RelativeGuard
import Dec27CRTargetGuard

/-! A normalized square with its numerator, denominator and three coefficients retained. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid CRSplit ResidualTransfer

def scaleTwo (n : ℤ) := if n%2=0 then (1:ℤ) else 2

structure SafeRow (n : ℤ) (P : ℕ) (k : ℤ) : Prop where
  mark : Full.TargetRow n 1 1 0 0 P k
  odd : ∀ p : ℕ, p.Prime → 2<p → p≤P → ¬(p:ℤ)∣W n (rawC n k) (rawD n k)
  big : 80*(|n| +2)<k

structure Seed (n : ℤ) (P : ℕ) (k C D : ℤ) (U : Vec ℤ) : Prop where
  safe : SafeRow n P k
  data : Data n C D U
  chart : Frame n k C D (scaleTwo n ^2)
  re : scaleTwo n*U.r= -k^2
  lin : scaleTwo n*U.s=2*k
  quad : scaleTwo n*U.t=2

variable {n k C D e : ℤ} {P : ℕ} {U : Vec ℤ}

theorem make_seed (h : SafeRow n P k) (f : Frame n k C D e)
    (sqU : mul n U U = ⟨C,-D,0⟩)
    (ht : IsCoprime D C ∧ ∃ z : ℤ, D∣C+3*z^2)
    (el : e=scaleTwo n^2)
    (r : scaleTwo n*U.r= -k^2) (s : scaleTwo n*U.s=2*k)
    (t : scaleTwo n*U.t=2) :
    ∃ C D : ℤ, ∃ U : Vec ℤ, Seed n P k C D U := by
  obtain ⟨cp,w,a⟩ := f.bounds
  exact ⟨C,D,U,h,⟨sqU,cp,f.ratio.1,ht.1,a.ne',lt_of_le_of_lt (sq_nonneg C) w,ht.2⟩,
    el ▸ f,r,s,t⟩

theorem SafeRow.seed (row : SafeRow n P k) :
    ∃ C D : ℤ, ∃ U : Vec ℤ, Seed n P k C D U := by
  have big := row.big
  have sp : Split (k^3-n) := fun p pp d => (row.mark.support p pp d).1
  have cp : IsCoprime (k^3-n) k := by
    obtain ⟨u,v,q⟩ := row.mark.cop
    exact ⟨-v,u+v*k^2,by linear_combination q⟩
  have pk := row.mark.parity
  by_cases h : 2∣k
  · obtain ⟨u,rfl⟩ := h
    have f : Frame n (2*u) (4*u^4+4*n*u) ((2*u)^3-n) 4 :=
      ⟨by ring,by ring,by decide,big,sp,cp⟩
    have he : scaleTwo n=2 := if_neg (by omega)
    refine make_seed (U:=⟨-2*u^2,2*u,1⟩) row f ?_ ?_ (by rw [he];decide)
      (by rw [he];ring) (by rw [he]) (by rw [he];ring)
    · apply Vec.ext <;> simp only [mul] <;> ring
    exact f.reduce (by simpa using sp.two.pow_right (n:=2)) (2*u^2) (by ring)
  have f : Frame n k (k^4+8*n*k) (4*(k^3-n)) 1 :=
    ⟨by ring,by ring,by decide,big,sp,cp⟩
  have he : scaleTwo n=1 := if_pos (by omega)
  refine make_seed (U:=⟨-k^2,2*k,2⟩) row f ?_ ?_ (by rw [he];decide)
    (by rw [he];ring) (by rw [he];ring) (by rw [he];ring)
  · apply Vec.ext <;> simp only [mul] <;> ring
  have ck := Int.prime_two.coprime_iff_not_dvd.mpr h
  have ck4 : IsCoprime 4 (k^4) := by
    simpa using (ck.pow_right (n:=4)).pow_left (m:=2)
  have cc : IsCoprime 4 (k^4+8*n*k) := by
    apply ResidualTransfer.cop_mod ck4
    exact Int.modEq_iff_dvd.mpr ⟨2*n*k,by ring⟩
  exact four cc rfl (f.reduce ⟨0,1,by ring⟩ (k^2) (by ring))
    (by simpa using sp.two.pow_right (n:=2)) (k^2) ⟨k^4+2*n*k,by ring⟩

#print axioms SafeRow.seed

end ThreeCubesResearch.CubicBalance

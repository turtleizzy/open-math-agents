import RamifiedPrimeDirectionSquare

/-! For a prime leading coefficient the middle coefficient has no
coprimality restriction. A square discriminant already gives an integer root. -/
namespace ThreeCubesResearch.RamifiedSinglePrimeDirection
open RamifiedPrimeDirectionSquare SumOfThreeCubes

theorem integer_root (q A B S : ℤ) (prime : Prime q)
    (square : S^2=B^2-4*q*A) : ∃ t : ℤ, q*t^2+B*t+A=0 := by
  have par : (2:ℤ)∣B+S := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    push_cast
    have z := congrArg (fun x:ℤ => (x:ZMod 2)) square
    push_cast at z
    have four : (4:ZMod 2)=0 := by decide
    rw [four,zero_mul,zero_mul,sub_zero] at z
    exact (show ∀ x y : ZMod 2, y^2=x^2 → x+y=0 by decide) _ _ z
  obtain ⟨r,hr⟩ := par
  have hs : S=2*r-B := by omega
  rw [hs] at square
  have prod : r*(B-r)=q*A := by nlinarith [square]
  have helper (i j : ℤ) (sum : i+j=B) (h : i*j=q*A) (div : q∣i) :
      ∃ t : ℤ, q*t^2+B*t+A=0 := by
    obtain ⟨z,hz⟩ := div
    have nz := prime.ne_zero
    have az : z*j=A := mul_left_cancel₀ nz (by linear_combination h-j*hz)
    refine ⟨-z,?_⟩
    rw [←sum,hz,←az]; ring
  have dv : q∣r*(B-r) := ⟨A,prod⟩
  rcases prime.dvd_mul.mp dv with h | h
  · exact helper r (B-r) (by ring) prod h
  · exact helper (B-r) r (by ring) (by simpa [mul_comm] using prod) h

theorem represents (n a b c u l h q S : ℤ)
    (source : a^3+(-a+9*b)^3+(3*c)^3=27*n) (prime : Prime q) (lu : ¬(3:ℤ)∣l)
    (direction : leading u l h=q)
    (square : S^2=(middle a b c u l h)^2-4*leading u l h*constant a b c u l h) :
    IsSumOfThreeCubes n := by
  rw [direction] at square
  obtain ⟨t,rt⟩ := integer_root q _ _ S prime square
  exact RamifiedPrimeDirectionSquare.represents n a b c u l h t source lu (direction ▸ rt)

#print axioms integer_root
#print axioms represents
end ThreeCubesResearch.RamifiedSinglePrimeDirection

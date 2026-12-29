import Dec29OrbitIntegral

/-! At cube-free levels outside the cubes modulo nine the scaled construction gives an integral binary form. -/
namespace ThreeCubesResearch.FOrbit

open CubeFreeResidual

def binary (j k e : ℤ) := k^3+2*e^3+9*j*k*e*(j*k+e)

theorem binary_id (j k e : ℤ) :
    binary j k e=(e+3*j^3*(2*e+3*j*k))^3+(k-3*j^2*(2*e+3*j*k))^3+
      (e+3*j*k-3*j^3*(2*e+3*j*k))^3 := by
  unfold binary
  ring

theorem binary_sound (j k e : ℤ) : SumOfThreeCubes.IsSumOfThreeCubes (binary j k e) :=
  ⟨_,_,_,binary_id j k e⟩

def Scaled (n : ℤ) := ∃ k H e : ℤ, k≠0 ∧ n=k^3+e*H*(H-e) ∧ 9*k^3∣H*(H-2*e)^3

theorem Scaled.sound {n : ℤ} (t : Scaled n) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨k,H,e,h,rfl,u⟩ := t
  exact scaled_one h u

theorem scaled_iff {n : ℤ} (hn : CubeFree n.natAbs)
    (nc : ∀ k : ℤ, ¬ n≡k^3 [ZMOD 9]) :
    Scaled n ↔ ∃ j k e, k≠0 ∧ n=binary j k e := by
  constructor
  · rintro ⟨k,H,e,h,hb,p⟩
    obtain ⟨j,s,t⟩ := no_fraction hn h hb p
    have q : (3:ℤ)∣j := by
      by_contra bad
      have d : IsCoprime ((3:ℤ)^2) (j^3) := (Int.prime_three.coprime_iff_not_dvd.mpr bad).pow
      have r : (9:ℤ)∣H := d.dvd_of_dvd_mul_right t
      apply nc k
      rw [Int.modEq_iff_dvd,hb]
      obtain ⟨i,rfl⟩ := r
      exact ⟨-e*i*(9*i-e),by ring⟩
    obtain ⟨a,rfl⟩ := q
    refine ⟨a,k,e,h,?_⟩
    rw [hb,s,binary]
    ring
  rintro ⟨j,k,e,h,rfl⟩
  refine ⟨k,2*e+3*j*k,e,h,?_,?_⟩
  · unfold binary;ring
  exact ⟨3*(2*e+3*j*k)*j^3,by ring⟩

#print axioms binary_id
#print axioms binary_sound
#print axioms Scaled.sound
#print axioms scaled_iff

end ThreeCubesResearch.FOrbit

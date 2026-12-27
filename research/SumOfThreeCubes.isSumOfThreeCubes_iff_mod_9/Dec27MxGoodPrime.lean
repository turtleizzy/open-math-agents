import Dec27MxLive

/-! The large-prime congruences lift to arbitrary powers. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {p : ℕ} [Fact p.Prime] {n k : ℤ}

theorem unit_of_cast {t : ℤ} (e : (t:ZMod p)≠0) :
    UnitPart (1*p) 1 t := by
  have pp := Int.prime_iff_natAbs_prime.mpr
    (show (p:ℤ).natAbs.Prime by simpa using (Fact.out : p.Prime))
  refine ⟨t,?_,(one_mul _).symm⟩
  rw [one_mul]
  exact pp.coprime_iff_not_dvd.mpr (fun h => e ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h))

theorem of_ordinary (hp : 500<p) (hn : ¬(p:ℤ)∣n)
    (hk : (p:ℤ)∣k → ∃ z : ℤ, z^3≡n [ZMOD p]) : Live n k p := by
  have en : (n:ZMod p)≠0 := fun h => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  have ek : (k:ZMod p)=0 → ∃ z : ZMod p, z^3=n := by
    intro h
    obtain ⟨z,hz⟩ := hk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
    exact ⟨z,by simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hz⟩
  obtain ⟨u,v,ht,hd,hr⟩ := CubicStep.Quad.ordinary hp en ek
  let w : ℤ := u.val
  let y : ℤ := v.val
  have ew : (w:ZMod p)=u := by simp [w]
  have ey : (y:ZMod p)=v := by simp [y]
  have eh : (p:ℤ)∣T n k w y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa [T,ew,ey] using ht
  have d : UnitPart (p:ℤ) 1 (w+y^2) := by
    rw [←one_mul (p:ℤ)]
    apply unit_of_cast
    simpa [ew,ey] using hd
  refine live (A:=1) one_ne_zero (support_one _) d (one_dvd _) (one_dvd _)
    (by simpa using eh) ?_
  rcases hr with h|h
  · left;apply unit_of_cast;simpa [W,ew,ey] using h
  right;apply unit_of_cast;simpa [Y,ew,ey] using h

#print axioms of_ordinary
end ThreeCubesResearch.GUCone.Approx.Fixed

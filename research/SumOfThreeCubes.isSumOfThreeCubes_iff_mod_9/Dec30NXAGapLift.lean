import Dec30NXAGapForm

/-! Lifting the cubic norm to any residue equal to one modulo the prime. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

variable {p w b z : ℤ}

theorem lift (h : b ≡ w^3 [ZMOD p]) (i : IsCoprime w p) (u : IsCoprime 3 p)
    (d : z ≡ 1 [ZMOD p]) : ∃ k : ℤ, z ≡ k^3*b [ZMOD p^3] := by
  have y : (w^2)^3 ≡ b^2*z [ZMOD p] := by
    simpa [show (w^3)^2=(w^2)^3 by ring] using ((h.pow 2).mul d).symm
  obtain ⟨s,a⟩ := Solid.at_root (Toric.away_cube y.dvd i.pow_left u) 3
  have c : IsCoprime b p := Solid.cop_transfer h.symm i.pow_left
  obtain ⟨t,e⟩ := Solid.inverse (c.pow_right (n:=3))
  refine ⟨s*t,?_⟩
  have j := (a.mul_right (t^3*b)).trans
    (show b^2*z*(t^3*b) ≡ z [ZMOD p^3] by
      rw [show b^2*z*(t^3*b)=z*(b*t)^3 by ring]
      simpa using (e.pow 3).mul_left z)
  rw [show (s*t)^3*b=s^3*(t^3*b) by ring]
  exact j.symm

theorem norm_residue {q : ℕ} (h : q.Prime) (l : 3<q) (d : z ≡ 1 [ZMOD (q:ℤ)]) :
    ∃ a c t k : ℤ, z ≡ P a c t k [ZMOD (q:ℤ)^3] := by
  let : Fact q.Prime := ⟨h⟩
  obtain ⟨a,c,t,w,e,f⟩ := base l
  have j : B (a.val:ℤ) c.val t.val ≡ (w.val:ℤ)^3 [ZMOD (q:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
    unfold B U L K
    push_cast
    simp only [ZMod.natCast_zmod_val]
    exact f
  have u : IsCoprime 3 (q:ℤ) := by
    apply IsCoprime.symm
    apply (Nat.prime_iff_prime_int.mp h).coprime_iff_not_dvd.mpr
    intro r
    have := (Nat.prime_dvd_prime_iff_eq h Nat.prime_three).mp (by exact_mod_cast r)
    omega
  have i : IsCoprime (w.val:ℤ) q := by
    apply IsCoprime.symm
    apply (Nat.prime_iff_prime_int.mp h).coprime_iff_not_dvd.mpr
    intro r
    exact e (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr r)
  obtain ⟨k,r⟩ := lift j i u d
  exact ⟨a.val,c.val,t.val,k,r⟩

#print axioms norm_residue

end AGap

end ThreeCubesResearch.NX

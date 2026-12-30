import Dec30NXSyncPatch

/-! Lifting the specified unit cube root without changing its residue class. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n x : ℤ}

theorem lift (e : x^3 ≡ n [ZMOD m]) (w : IsCoprime (3*x^2) m) (k : ℕ) :
    ∃ y : ℤ, x ≡ y [ZMOD m] ∧ y^3 ≡ n [ZMOD m^k] := by
  have g : ∀ j : ℕ, ∃ y : ℤ, x ≡ y [ZMOD m] ∧ m^(j+1) ∣ y^3-n := by
    intro j
    induction j with
    | zero => exact ⟨x,Int.ModEq.refl _,by simpa using e.symm.dvd⟩
    | succ j ih =>
      obtain ⟨y,i,u,o⟩ := ih
      obtain ⟨r,s,t⟩ := cop_transfer ((i.pow 2).mul_left 3) w
      refine ⟨y-m^(j+1)*u*r,i.trans (Int.modEq_iff_dvd.mpr ⟨-m^j*u*r,?_⟩),
        u*s+3*y*m^j*u^2*r^2-(m^j)^2*m*u^3*r^3,?_⟩
      · rw [pow_succ]
        ring
      rw [pow_succ] at o
      rw [pow_succ,pow_succ]
      linear_combination o-m^j*m*u*t
  obtain ⟨y,i,t⟩ := g k
  exact ⟨y,i,(Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (Nat.le_succ _)).trans t)).symm⟩

#print axioms lift

end Sync

end ThreeCubesResearch.NX

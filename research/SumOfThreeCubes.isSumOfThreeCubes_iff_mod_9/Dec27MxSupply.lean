import Dec27MxOpen

/-! One residue class and a condition on primes outside it suffice
for simultaneous local solubility at a fixed frame. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {m n k q b u L : ℤ}

theorem cover (hn : n≠0) :
    ∃ m : ℤ, 0 < m ∧ 2∣m ∧ 3∣m ∧ n∣m ∧ Cover n m := by
  let F := (Nat.factorial 500:ℤ)
  have hf : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h (p : ℕ) (hp : 0<p) (h : p≤500) : (p:ℤ)∣F*|n| :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp h)) _
  have d : n∣F*|n| := dvd_mul_of_dvd_right ((dvd_abs _ _).mpr (dvd_refl _)) _
  refine ⟨F*|n|,mul_pos hf (abs_pos.mpr hn),h 2 (by decide) (by decide),
    h 3 (by decide) (by decide),d,?_⟩
  intro p hp e
  exact ⟨lt_of_not_ge (fun he => e (h p hp.pos he)),fun he => e (he.trans d)⟩

theorem CubeOn.mul (h : CubeOn m n k) (g : CubeOn m n q) : CubeOn m n (k*q) := by
  intro p hp e d
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact (pp.dvd_or_dvd d).elim (h p hp e) (g p hp e)

theorem cube_of_support (h : Supported m b) : CubeOn m n b := by
  intro p hp e d
  have pp : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  exact (pp.not_isUnit ((h (pp.coprime_iff_not_dvd.mpr e).symm).symm.isUnit_of_dvd d)).elim

theorem cube_of_inert (h : Inert q) : CubeOn m n q := by
  intro p _ _ d
  obtain ⟨z,hz⟩ := h.cube n
  exact ⟨z,hz.of_dvd d⟩

structure Supply (n m L b u : ℤ) : Prop where
  nonzero : n≠0
  positive : 0 < m
  two : 2∣m
  three : 3∣m
  partN : n∣m
  nonL : L≠0
  base : m∣L
  support : Supported m L
  nonB : b≠0
  fixed : Supported m b
  unit : IsCoprime L u
  apply : ∀ q : ℤ, q ≡ u [ZMOD L] → CubeOn m n q → All n (b*q)

theorem prepare (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ m L b u : ℤ, Supply n m L b u := by
  obtain ⟨m,hm,h2,h3,d,hc⟩ := cover hn
  obtain ⟨D,x,y,z,s⟩ := enter hn ha hm
  obtain ⟨L,nL,dL,sl,g⟩ := neighborhood hm.ne' s
  obtain ⟨b,v,ev,sb,hv⟩ := part m s.nonK
  have nb := left_ne_zero_of_mul (show b*v≠0 by rw [←ev];exact s.nonK)
  obtain ⟨u,cu,eu⟩ := unit_res ((sl s.unitD).pow_right (n:=3)) (sl hv)
  refine ⟨m,L,b,u,hn,hm,h2,h3,d,nL,dL,sl,nb,sb,cu,?_⟩
  intro q eq hq
  apply complete _ hc ((cube_of_support sb).mul hq)
  apply g
  rw [ev,mul_left_comm]
  exact ((eq.mul_left _).trans eu).mul_left _

#print axioms prepare
end ThreeCubesResearch.GUCone.Approx.Fixed

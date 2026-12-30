import Dec30QCPrime

/-! The cubic character of the primitive mark at three detects a split prime
where the level 3 is a noncube. Such a prime must divide the denominator. -/
namespace ThreeCubesResearch.QC

open CubicLocal TripleReciprocity

variable {a b c r s u : ℤ}

theorem symbol_neutral (hu : ¬ 3 ∣ b) (h : 3 ∣ a+b)
    (hc : ∀ p : ℕ, p.Prime → p%3=1 → (p:ℤ) ∣ a^2+a*b+b^2 →
      ∃ w : ZMod p, w^3=3) :
    9 ∣ a+b := by
  let C := factor a (-b)
  have he : C.norm = a^2+a*b+b^2 := by unfold C;rw [norm_factor];ring
  have hi : C.im = a+b := by simp [C,factor]
  have hn : ¬ (3:ℤ) ∣ C.norm := by
    intro hd
    have hd' : (3:ℤ) ∣ b^2 := by
      rw [he] at hd
      rw [show b^2 = (a^2+a*b+b^2)-a*(a+b) by ring]
      exact dvd_sub hd (dvd_mul_of_dvd_right h _)
    exact hu (Int.prime_three.dvd_of_dvd_pow hd')
  have hr : Regular [3] C := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact ⟨Nat.prime_three,by simpa using hn⟩
  have hg : Cubes [3] C := by
    intro p hp sp hd
    rw [he] at hd
    simpa using hc p hp sp hd
  obtain ⟨f,hf,he'⟩ := primary_reciprocity hr hg hn (hi.symm ▸ h)
  have h3 := hf 3 (by simp)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at he'
  rw [he'] at h3
  have h₀ : RamifiedSymbol.Ramified C 1 := by simpa [Value] using h3
  simpa [hi] using Int.modEq_zero_iff_dvd.mp (show C.im ≡ 0 [ZMOD 9] by
    simpa [show (1 : EisensteinResidual.Eis).im = 0 from rfl] using h₀.2)

theorem split_factor_forced (hab : IsCoprime a b) (hrs : IsCoprime r s) (sn : s≠0)
    (he : 2*c*pNum a b (3*r^3) s = u*qNum a b r (3*r^3) s)
    (hu : ¬ 3 ∣ b) (h : 3 ∣ a+b) (h' : ¬ 9 ∣ a+b) :
    ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ (p:ℤ) ∣ a^2+a*b+b^2 ∧
      (p:ℤ) ∣ c ∧ ¬ ∃ w : ZMod p, w^3=3 := by
  by_contra no
  apply h' (symbol_neutral hu h _)
  intro p hp sp hd
  let : Fact p.Prime := ⟨hp⟩
  by_contra hw
  apply no
  refine ⟨p,hp,sp,hd,?_,hw⟩
  by_contra hnc
  apply hw
  simpa using prime_cube hp sp hab hrs sn he hnc hd

#print axioms symbol_neutral
#print axioms split_factor_forced

end ThreeCubesResearch.QC

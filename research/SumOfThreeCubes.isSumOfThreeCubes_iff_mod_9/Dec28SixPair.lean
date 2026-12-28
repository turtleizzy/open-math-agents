import Dec28SixClasses

/-! Coprime parameter pairs in the progression and the converse modulo target primes. -/
namespace ThreeCubesResearch.Sixth

open GUCone.Approx

variable {M c d n j : ℤ} {p : ℕ}

theorem clean_pair (h : Row n j M c d) (cl : Clean M c d) : IsCoprime c d := by
  apply CRSplit.coprime_of_prime
  intro p hp hc hd
  by_cases dv : (p:ℤ)∣M
  · have md := dvd_sub (dvd_mul_of_dvd_right hd (B n j))
      (dvd_mul_of_dvd_left hc (A n j ^ 2))
    have f : (p:ℤ)∣bin n j c d :=
      dvd_add (dvd_pow md (by decide)) (dvd_mul_of_dvd_right (dvd_pow hc (by decide)) _)
    have hn : (p:ℤ)∣n := by simpa using dvd_add f (h.eq.of_dvd dv).dvd
    exact h.pin p hp dv hn hc
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
    (cl p (CRSplit.cp_cast hp (CRSplit.cast_ne dv)).symm hc hd)

theorem unit_pair (hp : p.Prime) (h : IsCoprime c d) (hn : (p:ℤ)∣n)
    (e : bin n j c d ≡ n [ZMOD p]) : ¬ (p:ℤ)∣c := by
  intro hc
  have f : (p:ℤ)∣bin n j c d := by simpa using dvd_sub hn e.dvd
  have hh := Nat.prime_iff_prime_int.mp hp
  let m := B n j*d-c*A n j^2
  have g : (p:ℤ)∣m^3 := by
    have q : (p:ℤ)∣K n j*c^3 := dvd_mul_of_dvd_right (dvd_pow hc (by decide)) _
    simpa [bin,form,m] using dvd_sub f q
  have hd : (p:ℤ)∣B n j*d := by
    rw [show B n j*d=m+c*A n j^2 by unfold m;ring]
    exact dvd_add (hh.dvd_of_dvd_pow g) (dvd_mul_of_dvd_left hc _)
  exact hh.not_isUnit (h.isUnit_of_dvd' hc
    ((hh.dvd_or_dvd hd).resolve_left (no_B hp (dvd_mul_of_dvd_right hn _))))

theorem Row.large (h : Row n j M c d) (hm : 0<M) (H : ℤ) :
    ∃ u v : ℤ, H<u ∧ H<v ∧ Row n j M u v ∧ IsCoprime u v := by
  obtain ⟨u,e,s⟩ := ResidualTransfer.large_lift c M (|H|) hm
  have hu := lt_of_le_of_lt (abs_nonneg _) s
  obtain ⟨w,f,l⟩ := avoid hu.ne' d M
  obtain ⟨v,g,t⟩ := ResidualTransfer.large_lift w (M*u) H (mul_pos hm hu)
  have a := h.move e (f.symm.trans (g.symm.of_dvd (dvd_mul_right _ _))).symm
  refine ⟨u,v,lt_of_le_of_lt (le_abs_self _) s,t,a,clean_pair a ?_⟩
  intro r cp dr dv
  apply l r cp dr
  simpa using dvd_add dv (g.of_dvd (dvd_mul_of_dvd_right dr M)).dvd

#print axioms Row.large

end ThreeCubesResearch.Sixth

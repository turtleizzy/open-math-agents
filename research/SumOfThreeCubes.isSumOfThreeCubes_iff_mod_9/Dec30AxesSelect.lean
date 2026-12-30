import Dec30AxesAdjust

/-! One of four small shifts is primitive at both primes. -/
namespace ThreeCubesResearch.Axes

variable {p ℓ B : ℕ} {a b x y u v R : ℤ}

def Clean (p : ℕ) (x y : ℤ) := ¬((p:ℤ)∣x ∧ (p:ℤ)∣y)

theorem Clean.stay (q : Clean p x y) {k : ℤ} (l : (p:ℤ)∣k) :
    Clean p (x+k*u) (y+k*v) := by
  rintro ⟨w,z⟩
  apply q
  exact ⟨by simpa using dvd_sub w (dvd_mul_of_dvd_left l u),
    by simpa using dvd_sub z (dvd_mul_of_dvd_left l v)⟩

theorem Clean.switch (hp : p.Prime) (q : Clean p u v) (r : ¬Clean p x y)
    {k : ℤ} (l : ¬(p:ℤ)∣k) : Clean p (x+k*u) (y+k*v) := by
  have c := not_not.mp r
  have g : IsCoprime (p:ℤ) k :=
    Int.isCoprime_iff_nat_coprime.mpr (by
      rw [Int.natAbs_natCast,hp.coprime_iff_not_dvd];exact fun h => l (Int.natCast_dvd.mpr h))
  rintro ⟨w,z⟩
  exact q ⟨g.dvd_of_dvd_mul_left (by simpa using dvd_sub w c.1),
    g.dvd_of_dvd_mul_left (by simpa using dvd_sub z c.2)⟩

theorem one_clean (h : BlockBasis a b (B:ℤ) R) (k : IsCoprime a b)
    (hp : p.Prime) (bp : 0< B) (c : ¬Clean p h.x h.y) : Clean p h.u h.v := by
  have w := not_not.mp c
  obtain ⟨i,j,r,s⟩ := generate h (by positivity)
  rintro ⟨e,f⟩
  have l : (p:ℤ)∣a := by rw [r];exact dvd_add (dvd_mul_of_dvd_right w.1 _) (dvd_mul_of_dvd_right e _)
  have t : (p:ℤ)∣b := by rw [s];exact dvd_add (dvd_mul_of_dvd_right w.2 _) (dvd_mul_of_dvd_right f _)
  obtain ⟨u,v,q⟩ := k
  have div := dvd_add (dvd_mul_of_dvd_right l u) (dvd_mul_of_dvd_right t v)
  rw [q,Int.natCast_dvd,Int.natAbs_one] at div
  exact hp.ne_one (Nat.eq_one_of_dvd_one div)

theorem select (h : BlockBasis a b (B:ℤ) R) (k : IsCoprime a b)
    (hp : p.Prime) (hl : ℓ.Prime) (ne : p≠ℓ) (bp : 0< B) :
    ∃ j : ℕ, j≤ p*ℓ ∧ Clean p (h.x+j*h.u) (h.y+j*h.v) ∧ Clean ℓ (h.x+j*h.u) (h.y+j*h.v) := by
  have l := one_clean h k hp bp
  have r := one_clean h k hl bp
  have co := (Nat.coprime_primes hp hl).mpr ne
  by_cases q : Clean p h.x h.y
  · by_cases w : Clean ℓ h.x h.y
    · exact ⟨0,Nat.zero_le _,by simpa using q,by simpa using w⟩
    · exact ⟨p,Nat.le_mul_of_pos_right _ hl.pos,q.stay (dvd_refl _),
        (r w).switch hl w (fun d => hl.coprime_iff_not_dvd.mp co.symm (Int.natCast_dvd_natCast.mp d))⟩
  by_cases w : Clean ℓ h.x h.y
  · exact ⟨ℓ,Nat.le_mul_of_pos_left _ hp.pos,
      (l q).switch hp q (fun d => hp.coprime_iff_not_dvd.mp co (Int.natCast_dvd_natCast.mp d)),
      w.stay (dvd_refl _)⟩
  exact ⟨1,Nat.mul_pos hp.pos hl.pos,
    (l q).switch hp q (fun d => hp.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp d))),
    (r w).switch hl w (fun d => hl.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp d)))⟩

#print axioms select

end ThreeCubesResearch.Axes

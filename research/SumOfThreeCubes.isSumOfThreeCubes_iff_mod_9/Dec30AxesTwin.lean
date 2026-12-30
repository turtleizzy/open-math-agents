import Dec30AxesStop

/-! Two denominator primes cannot share a unit coordinate below exponent seven fifths. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {a : ℕ}

theorem no_grid (f : Fixed n D A E T) (w : Primes p ℓ)
    (l : Tests A T E b p ℓ) (pb : 0< b) : False := by
  obtain ⟨P,y,o⟩ := fixed_den f w l pb (4*(p*ℓ))
  obtain ⟨L,U,V,a,s⟩ := frequent f w l pb y.le o
  obtain ⟨J,u⟩ := l (by positivity : 0≤(P:ℤ)^2*(L+(|U| +|V|)))
  obtain ⟨X,k,t,h⟩ := pure f w pb s (P+J)
  obtain ⟨c,q⟩ := u X (by omega) t
  exact stop pb a (by omega) (by omega) (o X (by omega) t) c q h

theorem impossible (f : Fixed n D A E T) (w : Twin D A E p ℓ)
    (l : Frozen b D A T) (pb : 0< b) : False :=
  no_grid f w.primes (tests f w l pb) pb

theorem same_prime (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (hp : p.Prime) (hl : ℓ.Prime) (d : (p:ℤ)∣D) (r : (ℓ:ℤ)∣D)
    (i : Fin 3) (u : ¬(p:ℤ)∣A i) (v : ¬(ℓ:ℤ)∣A i) : p=ℓ := by
  by_contra bad
  have g := f.turn i (p*ℓ) (Nat.mul_pos hp.pos hl.pos)
  have w : Twin D (RootBarrier.turn i A) (E*(p*ℓ)) p ℓ :=
    ⟨⟨hp,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,d,by simpa [RootBarrier.turn] using u,
        no_zero g hn nd⟩,
      ⟨hl,dvd_mul_of_dvd_right (dvd_mul_left _ _) _,r,by simpa [RootBarrier.turn] using v,
        no_zero g hn nd⟩,bad⟩
  apply impossible g w (freeze g _ rate) (by omega)
  obtain ⟨C,N,j⟩ := s
  exact ⟨C,N,fun q e => (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (j q e)⟩

#print axioms no_grid
#print axioms impossible
#print axioms same_prime

end ThreeCubesResearch.Axes

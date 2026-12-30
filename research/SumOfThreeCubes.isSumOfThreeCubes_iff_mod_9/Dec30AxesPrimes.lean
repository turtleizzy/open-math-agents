import Dec30AxesSelect

/-! Smooth divisors and global primitivity from two local tests. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {x y u v : ℤ} {h i j : ℕ}

theorem piece (hp : p.Prime) (hl : ℓ.Prime) (s : Smooth p ℓ B) (d : g∣B) :
    Smooth p ℓ g := by
  obtain ⟨a,b,rfl⟩ := s
  obtain ⟨c,e,r,w,l⟩ := Nat.dvd_mul.mp d
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp r
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hl).mp w
  exact ⟨i,j,l.symm⟩

theorem choose_side (s : Smooth p ℓ B) :
    p^i∣B ∨ ℓ^j∣B ∨ B∣p^i*ℓ^j := by
  obtain ⟨r,t,rfl⟩ := s
  rcases le_total i r with a|a
  · exact Or.inl (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ a) _)
  rcases le_total j t with c|c
  · exact Or.inr (Or.inl (dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ c) _))
  exact Or.inr (Or.inr (mul_dvd_mul (Nat.pow_dvd_pow _ a) (Nat.pow_dvd_pow _ c)))

theorem side_of_large (hp : 0< p) (hl : 0<ℓ) (s : Smooth p ℓ B) (l : p^i*ℓ^j< B) :
    p^i∣B ∨ ℓ^j∣B := by
  rcases choose_side (i:=i) (j:=j) s with e|e|e
  · exact Or.inl e
  · exact Or.inr e
  exact False.elim (l.not_ge (Nat.le_of_dvd (by positivity) e))

theorem smooth_clean (hp : p.Prime) (hl : ℓ.Prime) (s : Smooth p ℓ B)
    (k : x*v-y*u=(B:ℤ)) (a : Clean p x y) (c : Clean ℓ x y) : IsCoprime x y := by
  rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one]
  by_contra bad
  obtain ⟨q,hq,r⟩ := Nat.exists_prime_and_dvd bad
  have g : (q:ℤ)∣x := Int.natCast_dvd.mpr (r.trans (Nat.gcd_dvd_left ..))
  have w : (q:ℤ)∣y := Int.natCast_dvd.mpr (r.trans (Nat.gcd_dvd_right ..))
  have z := dvd_sub (dvd_mul_of_dvd_left g v) (dvd_mul_of_dvd_left w u)
  rw [k,Int.natCast_dvd_natCast] at z
  obtain ⟨i,j,rfl⟩ := s
  rcases hq.dvd_mul.mp z with l|l
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow l)
    exact a ⟨g,w⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hl).mp (hq.dvd_of_dvd_pow l)
    exact c ⟨g,w⟩

#print axioms piece
#print axioms side_of_large
#print axioms smooth_clean

end ThreeCubesResearch.Axes

import Dec30AxesTwin

/-! Two unit coordinates at each prime give a common choice over two primes. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {a : ℕ}

def UnitAt (A : Vec) (p : ℕ) := ∃ i : Fin 3, ¬(p:ℤ)∣A i

def Reduced (D : ℤ) (A : Vec) :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣D → UnitAt A p

theorem two_units (f : Fixed n D A E T) (hp : p.Prime) (d : (p:ℤ)∣D) (k : UnitAt A p) :
    (¬(p:ℤ)∣A 0 ∧ ¬(p:ℤ)∣A 1) ∨ (¬(p:ℤ)∣A 1 ∧ ¬(p:ℤ)∣A 2) ∨
    (¬(p:ℤ)∣A 2 ∧ ¬(p:ℤ)∣A 0) := by
  have g : (p:ℤ)∣A 0^3+A 1^3+A 2^3 := by
    rw [←cube,f.level]
    exact dvd_mul_of_dvd_right (dvd_pow d (by decide)) n
  have m : ¬((p:ℤ)∣A 0 ∧ (p:ℤ)∣A 1 ∧ (p:ℤ)∣A 2) := by
    rintro ⟨x,y,z⟩
    obtain ⟨i,h⟩ := k
    apply h
    fin_cases i
    · exact x
    · exact y
    · exact z
  have pr := Nat.prime_iff_prime_int.mp hp
  have l (i : Fin 3) : (p:ℤ)∣A i^3 ↔ (p:ℤ)∣A i :=
    ⟨fun h => pr.dvd_of_dvd_pow h,fun h => dvd_pow h (by decide)⟩
  have a : (p:ℤ)∣A 0 → (p:ℤ)∣A 1 → (p:ℤ)∣A 2 :=
    fun r s => (l 2).mp ((dvd_add_right (dvd_add ((l 0).mpr r) ((l 1).mpr s))).mp g)
  have b : (p:ℤ)∣A 1 → (p:ℤ)∣A 2 → (p:ℤ)∣A 0 :=
    fun r s => (l 0).mp ((dvd_add_left ((l 1).mpr r)).mp ((dvd_add_left ((l 2).mpr s)).mp g))
  have c : (p:ℤ)∣A 2 → (p:ℤ)∣A 0 → (p:ℤ)∣A 1 :=
    fun r s => (l 1).mp ((dvd_add_right ((l 0).mpr s)).mp ((dvd_add_left ((l 2).mpr r)).mp g))
  tauto

theorem shared (f : Fixed n D A E T)
    (hp : p.Prime) (hl : ℓ.Prime) (d : (p:ℤ)∣D) (r : (ℓ:ℤ)∣D)
    (u : UnitAt A p) (v : UnitAt A ℓ) : ∃ i : Fin 3, (¬(p:ℤ)∣A i) ∧ ¬(ℓ:ℤ)∣A i := by
  rcases two_units f hp d u with a|a|a <;> rcases two_units f hl r v with c|c|c <;>
    first | exact ⟨0,by tauto⟩ | exact ⟨1,by tauto⟩ | exact ⟨2,by tauto⟩

theorem unique_prime (f : Fixed n D A E T) (s : Slow a b T) (rate : 5*a<2*b)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n) (u : Reduced D A)
    (hp : p.Prime) (hl : ℓ.Prime) (d : p∣D.natAbs) (r : ℓ∣D.natAbs) : p=ℓ := by
  have k := Int.natCast_dvd.mpr d
  have j := Int.natCast_dvd.mpr r
  obtain ⟨i,t,y⟩ := shared f hp hl k j (u _ hp k) (u _ hl j)
  exact same_prime f s rate nd hn hp hl k j i t y

#print axioms shared
#print axioms unique_prime

end ThreeCubesResearch.Axes

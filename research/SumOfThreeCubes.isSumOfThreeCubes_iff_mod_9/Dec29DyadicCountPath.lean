import Dec29DyadicCountRow

/-! A single weak dyadic height bound supplies the path estimates needed for rationality. -/
namespace ThreeCubesResearch.DyadicCount

open Stride XS

def Light (T : ℕ → Vec) := ∃ J : ℕ, ∀ j ≥ J, ∀ i, |T (2^j) i|≤(2:ℤ)^j*2^(j/10000000000000)

variable {n : ℤ} {T : ℕ → Vec}

theorem Row.path (f : Row n T) (v : Light T) :
    ∃ (s : Path) (L : ℕ), (∀ j, s.T j=T (2^j)) ∧ Rate s n 2 1 L ∧
      ∀ j ≥ L, Width (4*j) (s.T j) := by
  have c (j : ℕ) (i : Fin 3) : (2:ℤ)^j ∣ T (2^(j+1)) i-T (2^j) i := by
    simpa using f.compatible (2^j) (2^(j+1)) (by positivity)
      (by positivity) (pow_dvd_pow _ j.le_succ) i
  choose w e using c
  have h (j : ℕ) : T (2^(j+1)) = T (2^j)+(2:ℤ)^j • w j := by
    ext i
    exact sub_eq_iff_eq_add'.mp (e j i)
  let s : Path := ⟨fun j => T (2^j),w,fun j => (2:ℤ)^j,h⟩
  obtain ⟨J,u⟩ := v
  have t (j : ℕ) (l : J≤ j) (hj : 3000000000000≤ j) (i : Fin 3) :
      |w j i|≤(2:ℤ)^(j/1000000000000) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ)<2^j)
    rw [← abs_of_pos (by positivity : (0:ℤ)<2^j),←abs_mul,abs_of_pos (by positivity : (0:ℤ)<2^j),←e]
    apply (abs_sub _ _).trans
    refine (add_le_add (u (j+1) (by omega) i) (u j l i)).trans ?_
    rw [←pow_add,←pow_add,←pow_add]
    have g : (2:ℤ)^(j+j/10000000000000)≤2^(j+1+(j+1)/10000000000000) :=
      pow_le_pow_right₀ (by decide) (by omega)
    apply (add_le_add le_rfl g).trans
    rw [←mul_two,←pow_succ]
    exact pow_le_pow_right₀ (by decide) (by omega)
  refine ⟨s,J+3000000000000,fun _ => rfl,⟨by decide,?_,?_,?_,?_,?_⟩,?_⟩
  · intro j _
    exact pow_ne_zero j (by decide : (2:ℤ)≠0)
  · intro j _
    exact pow_dvd_pow (2:ℤ) (Nat.le_succ j)
  · intro j _
    simp [s]
  · intro j _
    simpa [s,sq] using f.precise (2^j) (by positivity)
  · intro j l
    simpa [s,Width,Bits] using t j (by omega) (by omega)
  · intro j l i
    exact (u j (by omega) i).trans (by rw [←pow_add];exact pow_le_pow_right₀ (by decide) (by omega))

#print axioms Row.path

end ThreeCubesResearch.DyadicCount

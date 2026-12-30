import Dec29SwitchProject

/-! Extend the agreement of a compatible family to every modulus prime to E. -/
namespace ThreeCubesResearch.Switch

open Stride Seven RootBarrier FX.Mesh

variable {n D : ℤ} {A W v : Vec} {E B g q : ℕ} {T : ℕ → Vec}

theorem away (f : Fixed n D A E T) (h : 0< q) (l : g∣q)
    (w : 0< g) (c : E.Coprime g) : ∀ i, (g:ℤ)∣D*T q i-A i := by
  have y : IsCoprime (E:ℤ) (g:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using c)
  obtain ⟨r,p,_,d⟩ := RootBarrier.shift (by positivity) y 0 1
  have dz : g∣1+E*r.toNat := by
    have a : (g:ℤ)∣↑(1+E*r.toNat : ℕ) := by
      push_cast
      rw [Int.toNat_of_nonneg p,mul_comm]
      exact d
    exact_mod_cast a
  intro i
  have k := f.common w h (by omega) l dz i
  have u := (show (g:ℤ)∣↑(1+E*r.toNat : ℕ) by exact_mod_cast dz).trans (f.close _ i)
  rw [show D*T q i-A i=D*(T q i-T (1+E*r.toNat) i)+(D*T (1+E*r.toNat) i-A i) by ring]
  exact dvd_add (dvd_mul_of_dvd_right k _) u

theorem pair_parallel (f : Fixed n D A E T) (p : 0< B) (w : 0< g)
    (c : E.Coprime g) (cop : IsCoprime (g:ℤ) B)
    {a k : ℤ} (left : ∀ i, (g:ℤ)∣v i-k*A i^2)
    (right : ∀ i, (B:ℤ)∣v i-a*W i^2) (eq : ∀ i, (B:ℤ)∣T (g*B) i-W i) :
    Seven.parallel (g*B) v (T (g*B)) := by
  apply line_crt (by simp : (↑(g*B:ℕ):ℤ)=(g:ℤ)*B) cop
    (isCoprime_one_right : IsCoprime (B:ℤ) 1) (c:=k*D^2) (b:=a)
  · intro i
    have e := away f (by positivity : 0< g*B) (dvd_mul_right g B) w c i
    rw [show v i-k*D^2*T (g*B) i^2=
      v i-k*A i^2-k*(D*T (g*B) i-A i)*(D*T (g*B) i+A i) by ring]
    exact dvd_sub (left i) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _)
  · intro i
    rw [show 1*v i-a*T (g*B) i^2=v i-a*W i^2-a*(T (g*B) i-W i)*(T (g*B) i+W i) by ring]
    exact dvd_sub (right i) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (eq i) _) _)

#print axioms away
#print axioms pair_parallel

end ThreeCubesResearch.Switch

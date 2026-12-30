import Dec29SwitchHalve

/-! Compatibility transports a short direction from a higher modulus to a lower one. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier

variable {B U V q : ℕ} {n D : ℤ} {m j : ℤ} {A X Y : Vec} {T : ℕ → Vec} {E : ℕ}

theorem Lattice.lower (h : Lattice A Y q m j) (b : B∣q)
    (w : ∀ i, (B:ℤ)∣X i-Y i) : Lattice A X B m j := by
  have c (i : Fin 3) : Y i ≡ X i [ZMOD (B:ℤ)] := Int.modEq_iff_dvd.mpr (w i)
  have e (i : Fin 3) : slope A Y i ≡ slope A X i [ZMOD (B:ℤ)] :=
    ((Int.ModEq.refl (A 0^2)).mul ((c i).pow 2)).sub
      (((c 0).pow 2).mul (Int.ModEq.refl (A i^2)))
  have d := (Int.natCast_dvd_natCast.mpr b).trans h
  exact Int.modEq_iff_dvd.mp (((Int.ModEq.refl j).mul (e 1)).symm.trans
    ((Int.modEq_iff_dvd.mpr d).trans ((Int.ModEq.refl m).mul (e 2))))

theorem Lattice.down (f : Fixed n D A E T) (p : 0< B) (u : 0< U) (v : 0< V)
    (h : Lattice A (T U) q m j) (b : B∣q) (d : q∣U) (l : B∣V) :
    Lattice A (T V) B m j :=
  h.lower b (f.common p v u l (b.trans d))

theorem trans_line {a b c d e f : ℤ} (x : a*d=b*c) (y : c*f=d*e) (n : c≠0 ∨ d≠0) :
    a*f=b*e := by
  rcases n with h|h
  · apply mul_left_cancel₀ h
    linear_combination a*y+e*x
  · apply mul_left_cancel₀ h
    linear_combination f*x+b*y

#print axioms Lattice.down
#print axioms trans_line

end ThreeCubesResearch.Switch

import Dec30VTNUnit

/-! Congruent exceptional levels with identical local cube tests and different global lifting. -/
namespace ThreeCubesResearch.VT.Quart

open NX.Toric

set_option maxHeartbeats 2000000

variable {m l h j i : ℤ}

theorem level_mod (j m i : ℤ) : level j ≡ level (j+m*i) [ZMOD m] := by
  have e : j ≡ j+m*i [ZMOD m] := Int.modEq_of_dvd ⟨i,by ring⟩
  have a : Z j ≡ Z (j+m*i) [ZMOD m] := (e.mul_left 81).add_right 44
  have b : U j ≡ U (j+m*i) [ZMOD m] := (e.mul_left _).add_right _
  exact (((a.pow 2).mul_left (V^3)).add_right 1).add (a.mul (b.pow 3))

structure Window (m h j : ℤ) : Prop where
  nonneg : 0≤j
  solution : ∃ x y z : ℤ, x^3+y^3+z^3=level j
  all : ∀ i : ℤ, 0 ≤ i → i≤h → let s := j+m*i
    level j ≡ level s [ZMOD m] ∧ IsCoprime (Z s) m ∧ Local m (Z s) ∧
    Mixed (level s) (A s) 1 (C s) (D s) ∧
    Full (3*level s) (A s) 1 (C s) (D s) ∧ Full m (A s) 1 (C s) (D s) ∧
    (Trivial (A s) 1 ↔ i=0)

theorem window (p : 0 < m) (k : 0≤h) (r : 0≤l) : ∃ j : ℤ, l<j ∧ Window m h j := by
  obtain ⟨u,b,e⟩ := parameter p (show 0 ≤ m*h+l by positivity)
  have lu : l≤u := (le_add_of_nonneg_left (mul_nonneg p.le k)).trans b
  have un := r.trans lu
  have d : l<base u := by
    unfold base
    linarith [sq_nonneg u,pow_nonneg un 3]
  have o := (r.trans d.le)
  refine ⟨base u,d,o,solve _ o ⟨root u,start u⟩,?_⟩
  intro i hi ih s
  have g : 0 ≤ s := by unfold s;positivity
  have y := stable e i
  have x := (mul_le_mul_of_nonneg_left ih p.le).trans
    ((le_add_of_nonneg_right r).trans b)
  exact ⟨level_mod _ _ _,y.1,y.2,mixed _ g,full _ g,extra _ g y.2,
    (lift _ g).trans (global p hi x)⟩

#print axioms level_mod
#print axioms window

end ThreeCubesResearch.VT.Quart

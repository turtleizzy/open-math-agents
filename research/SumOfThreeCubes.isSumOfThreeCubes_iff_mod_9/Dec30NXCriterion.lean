import Dec30NXCleared

/-! An exact isotropic flag criterion for the signed three-cubes problem. Its general existence direction remains open. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual SumOfThreeCubes

set_option maxHeartbeats 2000000

def zeroLine (v : Vec Eis) : Prop := v.r*star v.r+v.s*star v.t+v.t*star v.s=0

def Good (n : ℤ) (v : Vec Eis) (p : Eis) : Prop :=
  let d := denominator v
  let T := triples v p
  zeroLine v ∧ d≠0 ∧ d ∣ T.r ∧ d ∣ T.s ∧ T.r^3+T.s^3+T.t^3=n*d^3

def HasFlag (n : ℤ) : Prop :=
  ∃ (q : Eis) (u : SmallGrid) (v : Vec Eis),
    q.norm ≤ twistBound n ∧ Good n v (phase n q u)

theorem to_flag {n x y z : ℤ} (hn : ¬∃ c : ℤ, c^3=n) (eq : x^3+y^3+z^3=n) :
    ∃ (q : Eis) (u : SmallGrid) (v : Vec Eis),
      q.norm ≤ twistBound n ∧ zeroLine v ∧ denominator v≠0 ∧
      triples v (phase n q u) = sc (denominator v) ⟨x,y,z⟩ := by
  obtain ⟨q,u,v,hq,hm,h,g⟩ := flagged hn eq
  rw [modulus_formula] at hm
  exact ⟨q,u,v,hq,h,Int.cast_ne_zero.mp hm,cleared h g⟩

theorem decode {n d : ℤ} {T : Vec ℤ} (hd : d≠0) (x : d ∣ T.r) (y : d ∣ T.s)
    (eq : T.r^3+T.s^3+T.t^3=n*d^3) : IsSumOfThreeCubes n := by
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  rw [ha,hb] at eq
  have z : d^3 ∣ T.t^3 := by
    refine ⟨n-a^3-b^3,?_⟩
    linear_combination eq
  obtain ⟨c,hc⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp z
  rw [hc] at eq
  refine ⟨a,b,c,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  linear_combination -eq

theorem pointwise {n : ℤ} (hn : ¬∃ c : ℤ, c^3=n) :
    IsSumOfThreeCubes n ↔ HasFlag n := by
  constructor
  · rintro ⟨x,y,z,eq⟩
    obtain ⟨q,u,v,hq,hv,hd,h⟩ := to_flag hn eq.symm
    refine ⟨q,u,v,hq,?_⟩
    simp only [Good,h,sc]
    refine ⟨hv,hd,dvd_mul_right _ _,dvd_mul_right _ _,?_⟩
    linear_combination -(denominator v)^3*eq
  · rintro ⟨q,u,v,_,_,hd,hr,hs,e⟩
    exact decode hd hr hs e

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → (¬∃ a : ℤ, a^3=n) → HasFlag n := by
  constructor
  · exact fun h n ha hn => (pointwise hn).mp ((h n).mpr ha)
  · intro h n
    refine ⟨mod_9_of_isSumOfThreeCubes n,fun ha => ?_⟩
    by_cases hc : ∃ a : ℤ, a^3=n
    · obtain ⟨a,rfl⟩ := hc
      exact ⟨a,0,0,by simp⟩
    · exact (pointwise hc).mpr (h n ha hc)

#print axioms to_flag
#print axioms decode
#print axioms pointwise
#print axioms criterion

end ThreeCubesResearch.NX

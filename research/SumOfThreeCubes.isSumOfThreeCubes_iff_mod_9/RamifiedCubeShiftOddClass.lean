import SylvesterIntegralCoordinate

/-! Elementary arithmetic for the ray class criterion. The Selmer descent,
class field theory and converse theorems are paper inputs in the companion note. -/
namespace ThreeCubesResearch.RamifiedCubeShiftOddClass

/-- Progression dividing the prescribed cubic polynomial by its forced factor 3. -/
theorem ramified_progression {n : ℤ} (hn : n%9=3 ∨ n%9=6) :
    ∃ s j b : ℤ, (s=1 ∨ s= -1) ∧ s*n=3*j ∧ j%3=2 ∧
    (b=0 ∨ b=1) ∧ ∀ k : ℤ, let a := j+9*(2*k+b)^3
      a%2=1 ∧ a%3=2 ∧ 3*a=s*n+(3*(2*k+b))^3 := by
  obtain ⟨s,hs,hsn⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (s*n)%9=6 := by
    rcases hn with h|h
    · exact ⟨-1,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
  let j := s*n/3
  have hn3 : s*n=3*j := by dsimp [j]; omega
  have hj : j%3=2 := by omega
  let b := 1-(j%2)
  have hb : b=0 ∨ b=1 := by dsimp [b]; omega
  refine ⟨s,j,b,hs,hn3,hj,hb,?_⟩
  intro k
  dsimp
  have hr : (2*k+b)^3%2=b := by
    rcases hb with h|h <;> rw [h] <;> ring_nf <;> omega
  refine ⟨?_,by omega,?_⟩
  · dsimp [b] at hr ⊢; omega
  · rw [hn3]; ring

/-- The same signed progression that supplies all local integral pairs works
for the ordinary ray class criterion. -/
theorem local_candidates (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ s b : ℤ, (s=1 ∨ s= -1) ∧ 0≤b ∧ b<126 ∧ ∀ k : ℤ,
      let M := s*n+(126*k+b)^3
      SylvesterIntegralCoordinate.Good M ∧ ∀ (p : ℕ) [Fact p.Prime],
        ∃ x y : ℤ_[p], x^3+y^3=M := by
  obtain ⟨s,b,hs,hb,hb',h⟩ := SylvesterIntegralCoordinate.select n h4 h5
  exact ⟨s,b,hs,hb,hb',fun k => ⟨h k,fun p _ => SylvesterIntegralCoordinate.local_of_good (h k) p⟩⟩

theorem division_fields {M u v : ℚ} (hM : M≠0) :
    (u^3=4*M → (u^2/2)^3=2*M^2) ∧ (v^3=2*M^2 → (v^2/M)^3=4*M) := by
  constructor
  · intro h
    calc (u^2/2)^3 = (u^3)^2/8 := by ring
         _ = 2*M^2 := by rw [h]; ring
  · intro h
    field_simp
    calc v^6 = (v^3)^2 := by ring
         _ = _ := by rw [h]; ring

theorem negation_isogeny_model {a b M : ℚ} (h : a^3+b^3=M) :
    (-a^3)^2+M*(-a^3)=(-a*b)^3 := by
  linear_combination a^3*h

theorem residue_card_at_two :
    Fintype.card {P : ZMod 2 × ZMod 2 // P.2^2+P.2=P.1^3}=2 := by decide

private theorem cube_classes (a : ZMod 9) : a^3=0 ∨ a^3=1 ∨ a^3= -1 := by
  revert a; decide

private theorem no_unit_den : ∀ a b e : ZMod 9, ∀ M : ZMod 9,
    M=3 ∨ M=6 → a^3+b^3=M*e^3 → (e:ZMod 9)^3=0 := by
  intro a b e M hM h
  rcases hM with rfl|rfl <;> rcases cube_classes e with h₁|h₁|h₁ <;>
    first | exact h₁ | (rcases cube_classes a with h₂|h₂|h₂ <;>
      rcases cube_classes b with h₃|h₃|h₃ <;> rw [h₁,h₂,h₃] at h <;> exfalso <;> revert h <;> decide)

theorem three_dvd_common_denominator {a b e M : ℤ} (hM : M%9=3 ∨ M%9=6)
    (h : a^3+b^3=M*e^3) : 3∣e := by
  have h' : (a:ZMod 9)^3+(b:ZMod 9)^3=(M:ZMod 9)*(e:ZMod 9)^3 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow] using congrArg (fun u : ℤ => (u : ZMod 9)) h
  have hm' : (M:ZMod 9)=3 ∨ (M:ZMod 9)=6 := by
    rcases hM with hm|hm
    · exact Or.inl ((ZMod.intCast_eq_intCast_iff M 3 9).mpr hm)
    · exact Or.inr ((ZMod.intCast_eq_intCast_iff M 6 9).mpr hm)
  have hz := no_unit_den _ _ _ _ hm' h'
  have hd : (9:ℤ)∣e^3 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa using hz)
  have h₃ : (3:ℤ)∣e^3 := dvd_trans (by decide : (3:ℤ)∣9) hd
  exact (Int.prime_three.dvd_of_dvd_pow h₃)

/-- The bounded lift for the single auxiliary ideal at the split prime 3.
The first congruence selects the unique cube-root class modulo 9. -/
theorem split_ray_lift (k : ℤ) :
    let M := 9*k+7
    let c := 2+3*(k%3)
    0≤c ∧ c<9 ∧ ((c-3)^3+16*M^2)%27=0 ∧ (c^3+16*M^2)%27=9 := by
  dsimp
  have hr := Int.emod_add_mul_ediv k 3
  have hc : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases hc with h|h|h <;> rw [h] at hr ⊢ <;>
    rw [← hr] <;> ring_nf <;> omega

theorem split_ray_example :
    (11493451/859698:ℚ)^3+(-9345331/859698:ℚ)^3+(-10)^3=105 ∧
    SylvesterIntegralCoordinate.Good 1105 := by
  constructor
  · norm_num
  · decide

theorem composite_ray_example :
    (8191/1094:ℚ)^3+(-6551/1094:ℚ)^3+(-1)^3=204 ∧
    SylvesterIntegralCoordinate.Good 205 := by
  constructor
  · norm_num
  · decide

theorem ramified_class_example :
    (4033/1014:ℚ)^3+(3527/1014:ℚ)^3+(-3)^3=78 ∧
    (7/2:ℚ)^3+(1/2:ℚ)^3+(-1)^3=42 := by norm_num

end ThreeCubesResearch.RamifiedCubeShiftOddClass
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.ramified_progression
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.local_candidates
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.division_fields
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.negation_isogeny_model
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.residue_card_at_two
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.three_dvd_common_denominator
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.composite_ray_example
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.ramified_class_example
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.split_ray_lift
#print axioms ThreeCubesResearch.RamifiedCubeShiftOddClass.split_ray_example

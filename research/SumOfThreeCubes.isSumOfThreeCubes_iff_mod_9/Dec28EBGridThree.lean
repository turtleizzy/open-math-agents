import Dec28EBGridRoots

namespace ThreeCubesResearch.FixedGrid

open NormGrid QuadraticAlgebra
variable {R : Type*} [CommRing R]

private theorem phase_mod :
    ∀ k : ZMod 9, 3*k≠0 →
    (3*k-(1+k^2)^3-(2*k^2)^3=1 ∨ 3*k-(1+k^2)^3-(2*k^2)^3=8) ∨
    (3*k-(-(1+k^2))^3-(-(2*k^2))^3=1 ∨ 3*k-(-(1+k^2))^3-(-(2*k^2))^3=8) := by
  decide +kernel

private theorem phase_res {k : ℤ} (u : ¬9∣3*k) :
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      ((3*k-(s*(1+k^2))^3-(s*(2*k^2))^3)%9=1 ∨
       (3*k-(s*(1+k^2))^3-(s*(2*k^2))^3)%9=8) := by
  have h : 3*(k:ZMod 9)≠0 := by
    intro q
    apply u
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (3*k) 9).mp
    simpa using q
  have lift {b : ℤ} (h : (b:ZMod 9)=1 ∨ (b:ZMod 9)=8) : b%9=1 ∨ b%9=8 := by
    have m : b ≡ 1 [ZMOD 9] ∨ b ≡ 8 [ZMOD 9] := by
      rw [show (9:ℤ)=((9:ℕ):ℤ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 9,←ZMod.intCast_eq_intCast_iff _ _ 9]
      simpa using h
    exact m
  rcases phase_mod k h with e|e
  · exact ⟨1,Or.inl rfl,lift (by simpa using e)⟩
  exact ⟨-1,Or.inr rfl,lift (by simpa using e)⟩

theorem hard_three {k : ℤ} (j : ¬9∣3*k) (r : ℕ) :
    Full ((3*k:ℤ):ZMod (3^r)) 27 := by
  obtain ⟨s,hs,hq⟩ := phase_res j
  obtain ⟨z,hz⟩ := root_three r hq
  push_cast at hz ⊢
  apply phase_lift (s:=(s:ZMod (3^r))) (z:=z)
  · rcases hs with rfl|rfl <;> simp
  · linear_combination hz
  have u : ((1+3*k^4:ℤ):ZMod 3)≠0 := by
    push_cast
    rw [show (3:ZMod 3)=0 by decide]
    simp
  simpa using unit_cast r u

theorem full_three {n : ℤ} (j : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (r : ℕ) :
    Full (n:ZMod (3^r)) 27 := by
  change ¬(n%9=4 ∨ n%9=5) at j
  by_cases h : n%9=1 ∨ n%9=8
  · obtain ⟨z,e⟩ := root_three (b:=n+243) r (by omega)
    exact one_lift (z:=z) (by simpa using e)
  by_cases p : (n-1)%9=1 ∨ (n-1)%9=8
  · obtain ⟨z,e⟩ := root_three r p
    push_cast at e
    exact (constant (z:=z) (x:=1) (by linear_combination e) (Or.inl rfl)).times27
  by_cases q : (n+1)%9=1 ∨ (n+1)%9=8
  · obtain ⟨z,e⟩ := root_three r q
    push_cast at e
    exact (constant (z:=z) (x:= -1) (by linear_combination e) (Or.inr rfl)).times27
  obtain ⟨k,rfl⟩ : 3∣n := by omega
  exact hard_three (by omega) r

#print axioms full_three

end ThreeCubesResearch.FixedGrid

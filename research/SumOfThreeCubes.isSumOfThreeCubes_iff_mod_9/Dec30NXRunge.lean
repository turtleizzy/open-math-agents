import Dec30NXRootBox

/-! Subquadratic growth on the rational auxiliary root branch, and finiteness in the complementary region. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root

theorem subquadratic {n : ℤ} (hn : ∀ a : ℤ, n≠a^3) {ε : ℝ} (he : 0<ε) :
    ∃ M : ℤ, ∀ x y z : ℤ, x^3+y^3+z^3=n → M<y+z →
      (∃ L : ℚ, ((y+z:ℤ):ℚ)*L^3+9*x*L+9*((y-z:ℤ):ℚ)=0) →
      |((y-z:ℤ):ℝ)| < ε*((y+z:ℤ):ℝ)^2 := by
  obtain ⟨M,hM⟩ := pair_sum_bound hn (1/ε)
  refine ⟨max M 0,?_⟩
  intro x y z h hc hs
  by_contra! bad
  have siz : ((y+z:ℤ):ℝ)^2 ≤ 1/ε*|((y-z:ℤ):ℝ)| := by
    rw [one_div,le_inv_mul_iff₀ he]
    exact bad
  exact not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hc)
    (hM x y z h (lt_of_le_of_lt (le_max_right _ _) hc) hs siz)

def large (n : ℤ) (R : ℝ) : Set (ℤ × ℤ × ℤ) :=
  {p | p.1^3+p.2.1^3+p.2.2^3=n ∧ 0<p.2.1+p.2.2 ∧ Supports p.1 p.2.1 p.2.2 ∧
    ((p.2.1+p.2.2:ℤ):ℝ)^2≤R*|((p.2.1-p.2.2:ℤ):ℝ)|}

theorem finite_regular {n : ℤ} (hn : ∀ a : ℤ, n≠a^3) (R : ℝ) :
    Set.Finite {p ∈ large n R | 4*n≠(p.2.1+p.2.2)^3} := by
  obtain ⟨M,hM⟩ := pair_sum_bound hn R
  have box := Set.finite_Icc (-(width n M)) (width n M)
  refine (box.prod (box.prod box)).subset ?_
  rintro ⟨x,y,z⟩ ⟨⟨hx,hc,hs,sz⟩,hne⟩
  obtain ⟨bx,by',bz⟩ := inside hx hc hs (hM x y z hx hc hs sz) hne
  exact ⟨abs_le.mp bx,abs_le.mp by',abs_le.mp bz⟩

theorem finite_large {n : ℤ} (hn : ∀ a : ℤ, n≠a^3) (ht : ∀ a : ℤ, n≠2*a^3)
    (R : ℝ) : (large n R).Finite := by
  apply (finite_regular hn R).subset
  intro p hp
  refine ⟨hp,?_⟩
  intro e
  have prime : Prime (2:ℤ) := by decide
  obtain ⟨a,ha⟩ := prime.dvd_of_dvd_pow
    (show (2:ℤ) ∣ (p.2.1+p.2.2)^3 from ⟨2*n,by linear_combination -e⟩)
  rw [ha] at e
  exact ht a (by linarith)

#print Supports
#print large
#check subquadratic
#print axioms subquadratic
#print axioms finite_regular
#print axioms finite_large
end Root

end ThreeCubesResearch.NX

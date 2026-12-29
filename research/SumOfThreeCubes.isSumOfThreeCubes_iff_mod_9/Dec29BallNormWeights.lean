import Dec29MapThreeCondition

/-! A contraction to the singular point would make one pair sum a unit on the whole ordinary normalized ball. -/
namespace ThreeCubesResearch.BallNorm

open ThreeCubesResearch.MapThree

variable {e g i r k n : ℤ}

/-- Valuations in twelfths after ordinary scalar normalization. -/
def coeff (e g i r n : ℤ) := 12*n+4*(e*(i+r)-g)

theorem nonconstant (he : e=1 ∨ e=2)
    (hj : 0 < i+r) (hk : k ≤ i) (hs : k ≤ 2)
    (hw : 0 ≤ weight e 1 i r k 2 n) :
    0 ≤ coeff e 1 i r n := by
  unfold weight at hw
  unfold coeff
  rcases he with rfl|rfl <;>
    rcases show i+r=1 ∨ i+r=2 ∨ i+r≥3 by omega with j|j|j <;> omega

theorem constant (h : (∃ m : ℤ, weight e 1 0 0 0 0 m=0) ∨
    weight e 1 0 0 0 2 n=2) :
    n=0 := by
  unfold weight at h
  rcases h with ⟨m,h⟩ | h <;> simp at h <;> omega

theorem bad_constant {K : Type*} [Field K] [CharP K 3]
    {A B V : Polynomial (Polynomial K)} {m D : ℤ}
    (he : e=1 ∨ e=2) (hi : Initial B V e 1)
    (h : Residue A B V) (hn : A≠0)
    (hj : jac (Polynomial.X*A) V =
        Polynomial.C (Polynomial.C ((D*m:ℤ):K))*A^2)
    (hb : e≠1 ∨ 3 ∣ D*m) :
    ∃ n : ℤ, weight e 1 0 0 0 2 n=2 ∧ n=0 := by
  have hne : Polynomial.eval 0 (Polynomial.eval 0 B) ≠ 0 := by
    intro h0
    have hcast : ((D*m:ℤ):K) ≠ 0 := (h.tame hj hn).mpr h0
    have hd : ¬3 ∣ D*m := (not_congr (CharP.intCast_eq_zero_iff K 3 _)).mp hcast
    have ht := necessary (show 0 ≤ e ∧ e ≤ 2 by omega) (by decide)
      hi h hj hn (Or.inr hd)
    omega
  obtain ⟨j,hj⟩ := hi.1 hne
  rcases hj with a|a
  · unfold weight at a
    simp at a
    omega
  exact ⟨j,a,constant (Or.inr a)⟩

#print axioms nonconstant
#print axioms constant
#print axioms bad_constant

end ThreeCubesResearch.BallNorm

import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Congruences excluding one nonzero neighboring level while the central
quadratic has a nonzero square discriminant. -/
namespace ThreeCubesResearch.AngularRootLocalSieve

private theorem stable_all {p : ℕ} [Fact p.Prime] {a x : ZMod p} (ha : a≠0)
    (P : ZMod p → Prop) (start : P x) (step : ∀ y, P y → P (y+a)) :
    ∀ t, P t := by
  have run : ∀ k : ℕ, P (x+k*a) := by
    intro k
    induction k with
    | zero => simpa using start
    | succ k ih =>
      convert step _ ih using 1; push_cast; ring
  intro t
  have h := run (((t-x)/a).val)
  rw [ZMod.natCast_zmod_val] at h
  rwa [div_mul_cancel₀ _ ha, add_sub_cancel] at h

theorem square_then_nonsquare {p : ℕ} [Fact p.Prime] (a : ZMod p)
    (ha : a≠0) (minus : IsSquare (-1 : ZMod p)) (odd : ringChar (ZMod p)≠2) :
    ∃ t : ZMod p, t≠0 ∧ ¬IsSquare (t^2+a) := by
  by_contra! no
  have step (x : ZMod p) (hn : x≠0) (hx : IsSquare x) : IsSquare (x+a) := by
    rcases hx with ⟨r,hr⟩
    have nz : r≠0 := by rintro rfl; simp_all
    simpa [hr,pow_two] using no r nz
  by_cases hsa : IsSquare a
  · have step' (x : ZMod p) (hx : IsSquare x) : IsSquare (x+a) := by
      by_cases hn : x=0
      · simpa [hn] using hsa
      · exact step x hn hx
    obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare odd
    exact hv (stable_all ha IsSquare IsSquare.zero step' v)
  · have step' (x : ZMod p) (hx : x≠0 ∧ IsSquare x) : x+a≠0 ∧ IsSquare (x+a) := by
      refine ⟨?_,step x hx.1 hx.2⟩
      intro h0
      have eq : (-1 : ZMod p)*x=a := by linear_combination -h0
      exact hsa (eq ▸ minus.mul hx.2)
    exact (stable_all ha (fun x : ZMod p => x≠0 ∧ IsSquare x)
      (x:=1) ⟨one_ne_zero,IsSquare.one⟩ step' 0).1 rfl

theorem prime_sieve {p : ℕ} [Fact p.Prime] (n j : ZMod p)
    (hj : 12*j≠0) (minus : IsSquare (-1 : ZMod p)) (odd : ringChar (ZMod p)≠2)
    (cubes : ∀ w : ZMod p, ∃ z, z^3=w) :
    ∃ z t : ZMod p, t≠0 ∧ t^2=12*(n-z^3)-3 ∧
      ¬IsSquare (12*(n-z^3)-3+12*j) := by
  obtain ⟨t,ht,hns⟩ := square_then_nonsquare (12*j) hj minus odd
  have nh : (12:ZMod p)≠0 := left_ne_zero_of_mul hj
  obtain ⟨z,hz⟩ := cubes (n-(t^2+3)/12)
  have eq : t^2=12*(n-z^3)-3 := by rw [hz]; field_simp; ring
  exact ⟨z,t,ht,eq,eq ▸ hns⟩

theorem prime_five_mod_twelve {p : ℕ} [Fact p.Prime] (hp : p%12=5)
    (n j : ZMod p) (hj : 12*j≠0) :
    ∃ z t : ZMod p, t≠0 ∧ t^2=12*(n-z^3)-3 ∧
      ¬IsSquare (12*(n-z^3)-3+12*j) := by
  apply prime_sieve n j hj
  · apply FiniteField.isSquare_neg_one_iff.mpr
    rw [ZMod.card p]; omega
  · rw [ringChar.eq (ZMod p) p]; omega
  · intro w
    by_cases hz : w=0
    · exact ⟨0,by simp [hz]⟩
    refine ⟨w^(2*(p/3)+1), ?_⟩
    rw [← pow_mul,show (2*(p/3)+1)*3=(p-1)*2+1 by omega,
      pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hz]
    simp

#print axioms prime_five_mod_twelve
#print axioms square_then_nonsquare
#print axioms prime_sieve
end ThreeCubesResearch.AngularRootLocalSieve

import Dec29FXBlockContent
import Dec29FXSieve

/-! The cubic coefficient test factors over a linear and a quadratic block. -/

namespace ThreeCubesResearch.FX

theorem cube_sixth (x : ℤ) : Cube x ↔ Sixth (x.natAbs^2) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.natAbs,by rw [Int.natAbs_pow]; ring⟩
  rintro ⟨y,h⟩
  have e : x.natAbs=y^3 := Nat.pow_left_injective (n:=2) (by decide)
    (show x.natAbs^2=(y^3)^2 by rw [h]; ring)
  rcases Int.natAbs_eq x with u|u
  · exact ⟨y,u.trans (by rw [e,Nat.cast_pow])⟩
  · exact ⟨-(y:ℤ),u.trans (by rw [e,Nat.cast_pow]; ring)⟩

theorem sixth_factors (d : ℕ) :
    Sixth d ↔ ∀ p : ℕ, 6 ∣ d.factorization p := by
  constructor
  · rintro ⟨x,rfl⟩ p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  intro h
  by_cases z : d = 0
  · subst d
    exact ⟨0,by decide⟩
  refine ⟨∏ p ∈ d.factorization.support, p^(d.factorization p / 6),?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_factorization_pow_eq_self z).symm.trans ?_
  unfold Finsupp.prod
  refine Finset.prod_congr rfl ?_
  intro p _
  rw [←pow_mul,Nat.div_mul_cancel (h p)]

private theorem six_zero : Sixth 0 := ⟨0,by decide⟩

private theorem six_pair (a b : ℕ) :
    (Sixth (a.gcd b) ∧ Sixth (a*b)) ↔ (Sixth a ∧ Sixth b) := by
  by_cases x : a = 0
  · simp [x,six_zero]
  by_cases y : b = 0
  · simp [y,six_zero]
  simp only [sixth_factors,Nat.factorization_gcd x y,Nat.factorization_mul x y,
    Finsupp.inf_apply,Finsupp.add_apply,←forall_and]
  exact forall_congr' fun p =>
    (show (6 ∣ min (a.factorization p) (b.factorization p) ∧
      6 ∣ a.factorization p + b.factorization p) ↔ _ from by omega)

private theorem places (a d r : ℕ) (hr : r ≤ d) :
    (6 ∣ 2*(a+d) ∧ 6 ∣ min (2*a) r ∧ 6 ∣ min (2*d) (2*a+r)) ↔
    (6 ∣ 2*a ∧ 6 ∣ 2*d ∧ 6 ∣ r) := by
  omega

private theorem factor_criterion (A D R : ℕ) (h : R ∣ D) :
    (Sixth ((A*D)^2) ∧ Sixth ((A^2).gcd R) ∧ Sixth ((D^2).gcd (A^2*R))) ↔
      (Sixth (A^2) ∧ Sixth (D^2) ∧ Sixth R) := by
  by_cases x : A=0
  · simp [x,six_zero,and_comm]
  by_cases y : D=0
  · simp [y,six_zero,six_pair]
  have z := ne_zero_of_dvd_ne_zero y h
  have w : R.factorization ≤ D.factorization := (Nat.factorization_le_iff_dvd z y).mpr h
  have u := pow_ne_zero 2 x
  have v := pow_ne_zero 2 y
  simp only [sixth_factors,Nat.factorization_gcd u z,
    Nat.factorization_gcd v (mul_ne_zero u z),Nat.factorization_mul u z,
    Nat.factorization_pow,Nat.factorization_mul x y,
    Finsupp.inf_apply,Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,←forall_and]
  exact forall_congr' fun p => places _ _ _ (w p)

def Quadratic (t d : ℤ) : Prop :=
  Cube d ∧ Sixth ((t.natAbs^2).gcd d.natAbs)

theorem block_factor (a t d : ℤ) :
    Passes (a+t) (a*t+d) (a*d) ↔ Cube a ∧ Quadratic t d := by
  have adj :
      content (d^2) ((a*t)^2) (a^2*d) =
        (d.natAbs^2).gcd (a.natAbs^2*((t.natAbs^2).gcd d.natAbs)) := by
    simp only [content,Int.natAbs_mul,Int.natAbs_pow,mul_pow,Nat.gcd_mul_left]
  have one :
      content (a^2) (t^2) d =
        (a.natAbs^2).gcd ((t.natAbs^2).gcd d.natAbs) := by
    simp only [content,Int.natAbs_pow]
  have iff : (Cube (a*d) ∧ Sixth (content (a^2) (t^2) d) ∧
      Sixth (content (d^2) ((a*t)^2) (a^2*d))) ↔ Cube a ∧ Quadratic t d := by
    rw [Quadratic,cube_sixth,cube_sixth,cube_sixth,Int.natAbs_mul,one,adj]
    exact factor_criterion _ _ _ (Nat.gcd_dvd_right _ _)
  constructor
  · rintro ⟨h,det,s⟩
    rw [Sieve,block_content det,block_adj_content det] at s
    exact iff.mp ⟨⟨h,det⟩,s⟩
  intro p
  obtain ⟨⟨h,det⟩,s⟩ := iff.mpr p
  refine ⟨h,det,?_⟩
  rwa [Sieve,block_content det,block_adj_content det]

#print axioms cube_sixth
#print axioms sixth_factors
#print axioms block_factor

end ThreeCubesResearch.FX

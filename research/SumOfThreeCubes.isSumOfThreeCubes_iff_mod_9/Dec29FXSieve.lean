import Dec29FXContent

/-! A nonnegative test on the coefficients of a split monic cubic. -/

namespace ThreeCubesResearch.FX

def Cube (a : ℤ) : Prop := ∃ x : ℤ, a = x^3
def Sixth (a : ℕ) : Prop := ∃ x : ℕ, a = x^6

private def NCube (a : ℕ) : Prop := ∃ x : ℕ, a = x^3

private theorem zero_cube : NCube 0 := ⟨0,by decide⟩

private theorem cube_abs (a : ℤ) : Cube a ↔ NCube a.natAbs := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.natAbs,Int.natAbs_pow x 3⟩
  rintro ⟨x,hx⟩
  rcases Int.natAbs_eq a with u|u
  · exact ⟨x,by nth_rw 1 [u]; rw [hx,Nat.cast_pow]⟩
  · exact ⟨-(x:ℤ),by nth_rw 1 [u]; rw [hx,Nat.cast_pow]; ring⟩

private theorem sixth_square (d : ℕ) : Sixth (d^2) ↔ NCube d := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,Nat.pow_left_injective (n:=2) (by decide) ?_⟩
    simpa only [←pow_mul] using h
  · rintro ⟨x,rfl⟩
    exact ⟨x,by ring⟩

private theorem cube_factor (d : ℕ) :
    NCube d ↔ ∀ p : ℕ, 3 ∣ d.factorization p := by
  constructor
  · rintro ⟨x,rfl⟩ p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  intro h
  by_cases z : d = 0
  · rw [z]
    exact zero_cube
  refine ⟨∏ p ∈ d.factorization.support, p^(d.factorization p / 3),?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_factorization_pow_eq_self z).symm.trans ?_
  unfold Finsupp.prod
  refine Finset.prod_congr rfl ?_
  intro p _
  rw [←pow_mul,Nat.div_mul_cancel (h p)]

private theorem two_places (a b : ℕ) :
    (3 ∣ a ∧ 3 ∣ b) ↔ (3 ∣ min a b ∧ 3 ∣ a+b) := by
  omega

private theorem three_places (a b c : ℕ) :
    (3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c) ↔
    (3 ∣ min a (min b c) ∧ 3 ∣ min (a+b) (min (b+c) (c+a)) ∧ 3 ∣ a+b+c) := by
  omega

private theorem two (a b : ℕ) :
    (NCube a ∧ NCube b) ↔ (NCube (a.gcd b) ∧ NCube (a*b)) := by
  by_cases x : a=0
  · simp [x,zero_cube]
  by_cases y : b=0
  · simp [y,zero_cube]
  simp only [cube_factor,Nat.factorization_gcd x y,Nat.factorization_mul x y,
    Finsupp.inf_apply,Finsupp.add_apply,←forall_and]
  exact forall_congr' fun p => two_places _ _

private theorem three (a b c : ℕ) :
    (NCube a ∧ NCube b ∧ NCube c) ↔
    (NCube (a.gcd (b.gcd c)) ∧ NCube ((a*b).gcd ((b*c).gcd (c*a))) ∧ NCube (a*b*c)) := by
  by_cases x : a=0
  · simpa [x,zero_cube] using two b c
  by_cases y : b=0
  · simpa [y,zero_cube, mul_comm c a] using two a c
  by_cases z : c=0
  · simpa [z,zero_cube] using two a b
  have u := mul_ne_zero x y
  have v := mul_ne_zero y z
  have w := mul_ne_zero z x
  simp only [cube_factor,Nat.factorization_gcd x (Nat.gcd_ne_zero_left y),
    Nat.factorization_gcd y z,
    Nat.factorization_gcd u (Nat.gcd_ne_zero_left v),Nat.factorization_gcd v w,
    Nat.factorization_mul u z,Nat.factorization_mul x y,
    Nat.factorization_mul y z,Nat.factorization_mul z x,
    Finsupp.inf_apply,Finsupp.add_apply,←forall_and]
  exact forall_congr' fun p => three_places _ _ _

/-- Two scalar gcds to evaluate once the determinant is known to be h cubed. -/
def Sieve (n e h : ℤ) : Prop :=
  Sixth (content (n^2) e (h^2)) ∧ Sixth (content (e^2) (n*h^3) (h^4))

theorem sieve_iff {a b c h : ℤ} (det : a*b*c=h^3) :
    Sieve (a+b+c) (a*b+b*c+c*a) h ↔ Cube a ∧ Cube b ∧ Cube c := by
  have hv : NCube (a.natAbs*b.natAbs*c.natAbs) := by
    rw [← Int.natAbs_mul,← Int.natAbs_mul]
    exact (cube_abs _).mp ⟨h,det⟩
  rw [Sieve,content_eq det,adj_content_eq det,sixth_square,sixth_square,
    cube_abs,cube_abs,cube_abs,three]
  simp only [content, Int.natAbs_mul, hv, and_true]

/-- The test only uses the three coefficients. -/
def Passes (n e v : ℤ) : Prop := ∃ h : ℤ, v = h^3 ∧ Sieve n e h

theorem passes_iff (a b c : ℤ) :
    Passes (a+b+c) (a*b+b*c+c*a) (a*b*c) ↔ Cube a ∧ Cube b ∧ Cube c := by
  constructor
  · rintro ⟨h,det,w⟩
    exact (sieve_iff det).mp w
  intro ok
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := ok
  have det : a*b*c=(x*y*z)^3 := by rw [hx,hy,hz]; ring
  exact ⟨x*y*z,det,(sieve_iff det).mpr ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩⟩

#print axioms sieve_iff
#print axioms passes_iff

end ThreeCubesResearch.FX

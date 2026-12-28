import Dec28CubeSmall

/-! One progression handles all the small-prime restrictions. -/
namespace ThreeCubesResearch.CubeFactor

variable {n m : ℤ}

theorem atNine_lift (h : AtNine n m) : ∃ v : ℤ, n*m=3*v := by
  obtain ⟨a,ha⟩ := h.1
  have hx : n*m ≡ 3*(a.val:ℤ) [ZMOD (9:ℕ)] :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by simpa using ha)
  obtain ⟨w,hw⟩ := hx.dvd
  exact ⟨a.val-3*w,by omega⟩

theorem progression (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ b : ℤ, 0≤b ∧ ∀ t : ℤ,
      let m := b+126*t
      2 ∣ m ∧ AtNine n m ∧ AtSeven n m := by
  have h : (n:ZMod 9)≠4 ∧ (n:ZMod 9)≠5 := by
    constructor
    · intro hx
      exact ha (.inl ((ZMod.intCast_eq_intCast_iff n 4 9).mp (by simpa using hx)))
    · intro hx
      exact ha (.inr ((ZMod.intCast_eq_intCast_iff n 5 9).mp (by simpa using hx)))
  obtain ⟨j,hj⟩ := choose9 n h.1 h.2
  obtain ⟨k,hk⟩ := choose7 n
  refine ⟨28*j.val+36*k.val,by positivity,?_⟩
  intro t
  refine ⟨⟨14*j.val+18*k.val+63*t,by ring⟩,?_,?_⟩
  · push_cast
    simpa [show (28:ZMod 9)=1 by decide,show (36:ZMod 9)=0 by decide,
      show (126:ZMod 9)=0 by decide] using hj
  · push_cast
    simpa [show (28:ZMod 7)=0 by decide,show (36:ZMod 7)=1 by decide,
      show (126:ZMod 7)=0 by decide] using hk

theorem supply (h2 : 2 ∣ m) (h9 : AtNine n m) (h7 : AtSeven n m) :
    let u := seed n m
    ∃ v r : ℤ, n*m=3*v ∧ n=leading u v ^ 3+factor u ^ 3*r ∧
      Good9 r ∧ Good7 r ∧ IsCoprime (factor u) (42*n) := by
  obtain ⟨v,hv⟩ := atNine_lift h9
  obtain ⟨r,hr⟩ := lift hv
  obtain ⟨hd,hg⟩ := seven h7 hv hr
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs := (ZMod.coe_int_isUnit_iff_isCoprime (factor (seed n m)) 7).mp (isUnit_iff_ne_zero.mpr hd)
  norm_num at hs
  have he : IsCoprime (factor (seed n m)) (6*n) := by
    obtain ⟨a,ha⟩ := h2
    apply coprime_factor
    refine ⟨36*n*a^3,?_⟩
    rw [seed,ha]
    ring
  exact ⟨v,r,hv,hr,nine h9 hv hr,hg,by rw [show 42*n=7*(6*n) by ring];exact hs.symm.mul_right he⟩

end ThreeCubesResearch.CubeFactor

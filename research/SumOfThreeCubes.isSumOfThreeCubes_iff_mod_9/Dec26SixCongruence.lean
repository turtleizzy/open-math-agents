import Dec26Cassels

/-! A mixed parity and modulus-nine restriction at six times a cube. -/
namespace ThreeCubesResearch.TripleReciprocity
open EisensteinResidual CubicLocal

theorem two_iff {C A : Eis} (hn : ¬2∣C.norm) (h : Value 2 C A) :
    2∣C.im ↔ A=1 := by
  have hh : InertSymbol.Symbol 2 C A := by simpa [Value] using h
  have iq : InertSymbol.Inert 2 := ⟨Nat.prime_two,rfl⟩
  constructor
  · intro d
    exact InertSymbol.unique iq hh (InertSymbol.real iq (by simpa using hn) (by simpa using d))
  · exact fun e => at_two (e ▸ h)

theorem primitive_two {a b : ℤ} (h : ¬(2∣a ∧ 2∣b)) : ¬2∣(factor a b).norm := by
  rw [norm_factor]
  have test : ∀ x y : ZMod 2, x^2-x*y+y^2=0 → x=0 ∧ y=0 := by decide +kernel
  intro dv
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (show (2:ℤ)∣a^2-a*b+b^2 from dv)
  push_cast at hx
  obtain ⟨ha,hb⟩ := test _ _ hx
  apply h
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb⟩

theorem six {a b z t : ℤ} (ht : ¬3∣t) (eq : a^3+b^3+z^3=6*t^3)
    (primitive : ¬(2∣a ∧ 2∣b ∧ 2∣z)) : a ≡ b [ZMOD 9] ↔ 2∣z := by
  have hn : Hard 6 := by decide
  have h3 := (hard_residues (scale hn ht) eq).2.2.1
  have hpar : 2∣a-b ↔ 2∣z := by
    have he := congrArg (fun v : ℤ => (v:ZMod 2)) eq
    push_cast at he
    have test : ∀ x y w s : ZMod 2, x^3+y^3+w^3=6*s^3 → (x-y=0 ↔ w=0) := by
      decide +kernel
    rw [show (2:ℤ)=((2:ℕ):ℤ) by rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,
      ←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
    exact test _ _ _ _ he
  have h2 := primitive_two (a:=a) (b:=b)
    (fun h => primitive ⟨h.1,h.2,hpar.mp (dvd_sub h.1 h.2)⟩)
  have cop : IsCoprime 6 (a^2-a*b+b^2) := by
    rw [←norm_factor,show (6:ℤ)=3*2 by decide]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr h3).mul_left
      (Int.prime_two.coprime_iff_not_dvd.mpr h2)
  obtain ⟨f,hf,hp⟩ := homogeneous (l:=[3,2]) hn ht eq (by decide) (by decide) cop
  have hv := nine_iff h3 (hf 3 (by simp))
  have hw := two_iff h2 (hf 2 (by simp))
  have hh : f 3=1 ↔ f 2=1 := by
    change f 3*(f 2*1)=1 at hp
    rw [mul_one] at hp
    constructor
    · intro h; rwa [h,one_mul] at hp
    · intro h; rwa [h,mul_one] at hp
  rw [←hpar]
  change a ≡ b [ZMOD 9] ↔ 2∣(factor a b).im
  rw [hw,←hh,←hv]
  exact ⟨fun h => Int.modEq_iff_dvd.mp h.symm,
    fun h => (Int.modEq_iff_dvd.mpr (show 9∣a-b from h)).symm⟩

theorem six_integral {a b z : ℤ} (eq : a^3+b^3+z^3=6) :
    a ≡ b [ZMOD 9] ↔ 2∣z := by
  apply six (t:=1) (by decide) (by simpa using eq)
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
  have hv8 : (8:ℤ)∣6 := by
    rw [←eq,hu,hv,hw]
    exact ⟨u^3+v^3+w^3,by ring⟩
  omega

end ThreeCubesResearch.TripleReciprocity

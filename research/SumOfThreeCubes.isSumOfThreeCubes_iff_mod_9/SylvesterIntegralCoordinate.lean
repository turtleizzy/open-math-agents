import FixedCoordinateLocal

/-! The progression, local pairs, and conditional transfer from a rational pair.
The prime-value and rank theorems in the accompanying note are external. -/
namespace ThreeCubesResearch.SylvesterIntegralCoordinate

def Good (a : ℤ) : Prop := (a%9=7 ∨ a%9=8) ∧
    a%7≠0 ∧ a%7≠3 ∧ a%7≠4 ∧ a%2=1
deriving Decidable

private theorem periodic {a b : ℤ} (h : a ≡ b [ZMOD 126]) (hb : Good b) : Good a := by
  have h₉ : a%9=b%9 := Int.ModEq.of_dvd (by decide : (9:ℤ)∣126) h
  have h₇ : a%7=b%7 := Int.ModEq.of_dvd (by decide : (7:ℤ)∣126) h
  have h₂ : a%2=b%2 := Int.ModEq.of_dvd (by decide : (2:ℤ)∣126) h
  simpa only [Good,h₉,h₇,h₂] using hb

private def sign (b : Bool) : ℤ := if b then 1 else -1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ i : Fin 126, i.val%9≠4 → i.val%9≠5 →
    ∃ e : Bool, ∃ b : Fin 126, Good (sign e*i.val+(b.val:ℤ)^3) := by decide +kernel

theorem select (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5) :
    ∃ s b : ℤ, (s=1 ∨ s= -1) ∧ 0≤b ∧ b<126 ∧ ∀ k : ℤ, Good (s*n+(126*k+b)^3) := by
  let i : Fin 126 := ⟨(n%126).toNat,by omega⟩
  have hi : (i.val:ℤ)=n%126 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h₀ : i.val%9≠4 ∧ i.val%9≠5 := by omega
  obtain ⟨e,b,h⟩ := table i h₀.1 h₀.2
  refine ⟨sign e,b.val,by cases e <;> decide,by positivity,by exact_mod_cast b.isLt,?_⟩
  intro k
  apply periodic _ h
  have h₁ : n ≡ (i.val:ℤ) [ZMOD 126] := by rw [hi]; change n%126=n%126%126; omega
  have h₂ : 126*k+(b.val:ℤ) ≡ (b.val:ℤ) [ZMOD 126] := by
    apply Int.modEq_iff_dvd.2; exact ⟨-k,by ring⟩
  exact ((Int.ModEq.refl (sign e)).mul h₁).add (h₂.pow 3)

theorem local_of_good {a : ℤ} (ha : Good a) (p : ℕ) [Fact p.Prime] :
    ∃ x y : ℤ_[p], x^3+y^3=a := by
  apply FixedCoordinateLocal.local_pair a ha.1 _ p
  constructor <;> intro h
  · have eq : (a:ZMod 7)=((3:ℤ):ZMod 7) := by simpa using h
    exact ha.2.2.1 ((ZMod.intCast_eq_intCast_iff ..).mp eq)
  · have eq : (a:ZMod 7)=((4:ℤ):ZMod 7) := by simpa using h
    exact ha.2.2.2.1 ((ZMod.intCast_eq_intCast_iff ..).mp eq)

theorem transfer {R : Type*} [CommRing R] {s n v x y : R}
    (hs : s=1 ∨ s= -1) (hp : x^3+y^3=s*n+v^3) :
    (s*x)^3+(s*y)^3+(-s*v)^3=n := by
  rcases hs with rfl|rfl
  · linear_combination hp
  · linear_combination -hp

theorem integral_prime_iff (p : ℕ) (hp : Nat.Prime p) (hp₂ : 2<p) :
    (∃ x y : ℤ, x^3+y^3=p) ↔ ∃ j : ℤ, (p:ℤ)=3*j*(j+1)+1 := by
  constructor
  · rintro ⟨x,y,h⟩
    have fac : (x+y)*(x^2-x*y+y^2)=(p:ℤ) := by linear_combination h
    have pp : 2<(p:ℤ) := by exact_mod_cast hp₂
    have q₀ : 0≤x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
    have hs : 0<x+y := by
      by_contra! bad
      have := mul_nonpos_of_nonpos_of_nonneg bad q₀
      omega
    have dv : x+y∣(p:ℤ) := ⟨_,fac.symm⟩
    have aa := hp.eq_one_or_self_of_dvd (x+y).natAbs (by simpa using Int.natAbs_dvd_natAbs.mpr dv)
    have hx : ((x+y).natAbs:ℤ)=x+y := (Int.natCast_natAbs _).trans (abs_of_pos hs)
    have ss : x+y=1 := by
      rcases aa with first|second
      · omega
      · have hsp : x+y=(p:ℤ) := by omega
        rw [hsp] at fac
        have q₁ : x^2-x*y+y^2=1 := by nlinarith [fac, pp, q₀, mul_self_pos.mpr (show (p:ℤ)≠0 by omega)]
        have sq₁ : 9≤(x+y)^2 := by nlinarith [show 3≤x+y by omega,sq_nonneg (x+y-3)]
        nlinarith [sq_nonneg (x-y)]
    have hy : y=1-x := by omega
    rw [hy] at h
    exact ⟨-x,by linear_combination -h⟩
  · rintro ⟨j,h⟩
    exact ⟨-j,j+1,by linear_combination -h⟩

end ThreeCubesResearch.SylvesterIntegralCoordinate
#print axioms ThreeCubesResearch.SylvesterIntegralCoordinate.select
#print axioms ThreeCubesResearch.SylvesterIntegralCoordinate.local_of_good
#print axioms ThreeCubesResearch.SylvesterIntegralCoordinate.transfer

#print axioms ThreeCubesResearch.SylvesterIntegralCoordinate.integral_prime_iff

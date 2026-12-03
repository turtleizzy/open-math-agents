import FixedTotalCubicDiscriminants

/-! Everywhere locally integral sum planes with a square discriminant value and no integer point. -/
namespace ThreeCubesResearch.FixedTotalSquareNearCube

open FixedTotalCubicDiscriminants TotalSumLocalSeeds TotalSumSpectralStrip

def total (j : ℤ) : ℤ := 15+19845*j

theorem square_value (s : ℤ) :
    disc (2*s) (-8) (4*(s-3))=(8*(s^2-3*s+9))^2 := by unfold disc; ring

theorem cubic_shift (s t : ℤ) :
    pencil (2*s) (-8) (4*(s-3)) (t+3)=
    t^3+(9-2*s)*t^2+(15-8*s)*t-6*s-1 := by unfold pencil; ring

private theorem table : ∀ a : ZMod 49, pencil 30 (-8) 48 a≠0 := by decide +kernel

private theorem modTwo : (3:ZMod 2)≠0 ∧ ∀ a : ZMod 2, a^3+24=a := by decide
private theorem modThree : (19845:ZMod 3)=0 ∧ (6615:ZMod 3)=0 ∧ (49:ZMod 3)≠0 := by decide
private theorem modFive : (3:ZMod 5)≠0 ∧ (19845:ZMod 5)=0 ∧ (15:ZMod 5)=0 := by decide
private theorem modSeven : (3:ZMod 7)≠0 ∧ (19845:ZMod 7)=0 ∧ (15:ZMod 7)=1 := by decide

theorem no_root_at_seven (j : ℤ) (a : ZMod 49) :
    pencil (2*(total j:ZMod 49)) (-8) (4*((total j:ZMod 49)-3)) a≠0 := by
  have hs : (total j:ZMod 49)=15 := by
    unfold total; push_cast; rw [show (19845:ZMod 49)=0 by decide]; ring
  rw [hs]
  exact table a

theorem locally (j : ℤ) (p : ℕ) [hp : Fact p.Prime] :
    ∃ x y : ℤ_[p], cubic (total j:ℤ_[p]) x y=((total j)^3+24:ℤ) := by
  let s := total j
  let n := s^3+24
  change ∃ x y : ℤ_[p], cubic (s:ℤ_[p]) x y=(n:ℤ_[p])
  have pp := hp.out
  by_cases hbig : 11≤p
  · exact TotalSumGoodPlaces.padic hbig _ _
  have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> tauto
  rcases cases with rfl|rfl|rfl|rfl
  · apply TotalSumGoodPlaces.lift s n modTwo.1
    have eq : (n:ZMod 2)=(s:ZMod 2) := by
      dsimp [n]; push_cast; exact modTwo.2 _
    rw [eq]; exact uniform_small.1 _
  · let c := s-22
    let d := 7-6615*j
    let k := -6+245*j*(-528-66*19845*j)
    have val : (8:ℤ)^3+14^3+c^3-n=81*k := by dsimp [s,n,c,k,total]; ring
    have dif : (14:ℤ)-c=3*d := by dsimp [c,s,total,d]; ring
    have unit : (((14+c)*d:ℤ):ZMod 3)≠0 := by
      dsimp [c,s,total,d]; push_cast
      rw [modThree.1, modThree.2.1]
      norm_num
      exact modThree.2.2
    obtain ⟨y,hy⟩ := unit_lift 8 14 c n k d val dif unit
    rw [show (8:ℤ)+14+c=s by dsimp [c]; ring] at hy
    exact ⟨8,y,by simpa using hy⟩
  · apply TotalSumGoodPlaces.lift s n modFive.1
    have eq : (s:ZMod 5)=0 := by
      dsimp [s,total]; push_cast; rw [modFive.2.1,modFive.2.2]; ring
    rw [eq]; exact uniform_small.2.1 _
  · apply TotalSumGoodPlaces.lift s n modSeven.1
    have eq : (s:ZMod 7)=1 := by
      dsimp [s,total]; push_cast; rw [modSeven.2.1,modSeven.2.2]; ring
    rw [eq]; exact uniform_small.2.2 _

theorem no_integral (j x y z : ℤ) (sum : x+y+z=total j) :
    x^3+y^3+z^3≠(total j)^3+24 := by
  intro value
  let a := x+y
  let b := y+z
  let c := z+x
  have prod : a*b*c= -8 := by
    dsimp [a,b,c]; rw [← sum] at value; linarith only [show 3*((x+y)*(y+z)*(z+x))= -24 by linear_combination -value]
  have sm : a+b+c=2*total j := by dsimp [a,b,c]; linarith
  have nz : (-8:ℤ)≠0 := by decide
  have A := Int.natAbs_le_of_dvd_ne_zero (show a∣-8 from ⟨b*c,by rw [←prod]; ring⟩) nz
  have B := Int.natAbs_le_of_dvd_ne_zero (show b∣-8 from ⟨a*c,by rw [←prod]; ring⟩) nz
  have C := Int.natAbs_le_of_dvd_ne_zero (show c∣-8 from ⟨a*b,by rw [←prod]; ring⟩) nz
  have D := Int.natAbs_add_le a b
  have E := Int.natAbs_add_le (a+b) c
  rw [sm] at E
  simp [total] at E
  omega

end ThreeCubesResearch.FixedTotalSquareNearCube

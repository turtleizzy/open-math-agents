module

public import BoundedThreeReturnCharts
public import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Tactic

set_option exponentiation.threshold 600
set_option maxHeartbeats 1200000

namespace ThreeCubesResearch.BoundedThreeReturn
open BoundedThreeReturnPolynomial BoundedThreeReturnCharts SumOfThreeCubes

/-- The scaling menu also arranges k'≡3 modulo four when the sign-normalized
target is odd, if the same directions are used at 2. -/
public theorem scaling (v : ℤ) (hv : v%3=1) :
    ∃ u : ℤ, (u=1 ∨ u=13 ∨ u=19 ∨ u=31) ∧
      (u^3*v)%3=1 ∧ (u^3*v)%27≠1 ∧ (v%2=1 → (u^3*v)%4=3) := by
  by_cases h27 : v%27=1
  · by_cases h4 : v%4=1
    · refine ⟨31,by simp,?_⟩
      constructor
      · rw [Int.mul_emod]
        norm_num [hv]
      constructor
      · rw [Int.mul_emod]
        norm_num [h27]
      · rw [Int.mul_emod]
        norm_num [h4]
    · refine ⟨13,by simp,?_⟩
      constructor
      · rw [Int.mul_emod]
        norm_num [hv]
      constructor
      · rw [Int.mul_emod]
        norm_num [h27]
      · rw [Int.mul_emod]
        norm_num [h4]
        omega
  · by_cases h4 : v%4=1
    · refine ⟨19,by simp,?_⟩
      constructor
      · rw [Int.mul_emod]
        norm_num [hv]
      constructor
      · rw [Int.mul_emod]
        norm_num [h27]
      · rw [Int.mul_emod]
        norm_num [h4]
    · refine ⟨1,by simp,?_⟩
      constructor
      · rw [Int.mul_emod]
        norm_num [hv]
      constructor
      · rw [Int.mul_emod]
        norm_num [h27]
      · rw [Int.mul_emod]
        norm_num [h4]
        omega

private theorem progressions (v : ℤ) (h3 : v%3=1) (h27 : v%27≠1) :
    ∃ (r m t : ℤ), 0≤r ∧ r≤19 ∧ 0 < m ∧ v=r+m*t ∧ BoundedThreeReturnPolynomial.At v (1+t.natAbs) := by
  by_cases h4 : v%9=4
  · have he : v=4+9*(v/9) := by omega
    exact ⟨4,9,v/9,by decide,by decide,by decide,he,by simpa only [← he] using chart4 (v/9)⟩
  by_cases h7 : v%9=7
  · have he : v=7+9*(v/9) := by omega
    exact ⟨7,9,v/9,by decide,by decide,by decide,he,by simpa only [← he] using chart7 (v/9)⟩
  by_cases h10 : v%27=10
  · have he : v=10+27*(v/27) := by omega
    exact ⟨10,27,v/27,by decide,by decide,by decide,he,by simpa only [← he] using chart10 (v/27)⟩
  have he : v=19+27*(v/27) := by omega
  exact ⟨19,27,v/27,by decide,by decide,by decide,he,by simpa only [← he] using chart19 (v/27)⟩

private theorem tighten (k : ℤ) (A u t : ℕ) (q : ℕ) (hq : q≤24) (hu : u≤31)
    (hA : A≤10^352*(1+t)^q) (ht : 1+t≤30000*(1+k.natAbs)) :
    A*u ≤ 10^462*(1+k.natAbs)^q := by
  calc
    A*u ≤ (10^352*(30000*(1+k.natAbs))^q)*31 := Nat.mul_le_mul (hA.trans (by gcongr)) hu
    _ = ((10^352*30000^q)*31)*(1+k.natAbs)^q := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      calc
        _ ≤ (10^352*30000^24)*31 := by gcongr; norm_num
        _ ≤ _ := by decide

@[expose] public def Bounded (k : ℤ) : Prop :=
  ∃ D x y z : ℤ, ¬(3:ℤ)∣D ∧ x^3+y^3+z^3=D^3*(3*k) ∧
    D.natAbs≤10^462*(1+k.natAbs)^23 ∧ x.natAbs≤10^462*(1+k.natAbs)^24 ∧
    y.natAbs≤10^462*(1+k.natAbs)^24 ∧ z.natAbs≤10^462*(1+k.natAbs)^24

private theorem unit_one (k : ℤ) (hk : k%3=1) : Bounded k := by
  obtain ⟨u,hm,h3,h27,_⟩ := scaling k hk
  obtain ⟨r,m,t,rl,ru,mp,he,hw⟩ := progressions (u^3*k) h3 h27
  obtain ⟨D,a,b,c,hd,eqn,hD,ha,hb,hc⟩ := hw
  have hu : u.natAbs≤31 ∧ ¬(3:ℤ)∣u := by
    rcases hm with h|h|h|h <;> rw [h] <;> decide
  have he' : m*t=u^3*k-r := by omega
  have hmpos : 0 < m.natAbs := Int.natAbs_pos.mpr (ne_of_gt mp)
  have hru : r.natAbs≤19 := by omega
  have ht0 : t.natAbs≤(u.natAbs)^3*k.natAbs+r.natAbs := by
    calc
      _ ≤ t.natAbs*m.natAbs := Nat.le_mul_of_pos_right _ hmpos
      _ = (m*t).natAbs := by rw [Int.natAbs_mul,Nat.mul_comm]
      _ = (u^3*k-r).natAbs := by rw [he']
      _ ≤ (u^3*k).natAbs+(-r).natAbs := Int.natAbs_add_le _ _
      _ = _ := by rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg]
  have hu3 : u.natAbs^3≤31^3 := by gcongr; exact hu.1
  have ht1 : t.natAbs≤31^3*k.natAbs+19 := ht0.trans (by gcongr)
  have ht : 1+t.natAbs≤30000*(1+k.natAbs) := by norm_num at ht1; omega
  refine ⟨D*u,a,b,c,?_,?_,?_,?_,?_,?_⟩
  · intro z
    exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp z).elim hd hu.2
  · linear_combination eqn
  · rw [Int.natAbs_mul]
    exact tighten k _ _ _ 23 (by decide) hu.1 hD ht
  · simpa using tighten k _ 1 _ 24 (by decide) (by decide) ha ht
  · simpa using tighten k _ 1 _ 24 (by decide) (by decide) hb ht
  · simpa using tighten k _ 1 _ 24 (by decide) (by decide) hc ht

/-- Every hard level has an explicit prime-to-three denominator of polynomial
size, with power 23 for the denominator and 24 for the cleared numerators. -/
public theorem hard (k : ℤ) (hk : ¬(3:ℤ)∣k) : Bounded k := by
  by_cases h : k%3=1
  · exact unit_one k h
  have h' : (-k)%3=1 := by omega
  obtain ⟨D,a,b,c,hd,eqn,hD,ha,hb,hc⟩ := unit_one (-k) h'
  simp only [Int.natAbs_neg] at hD ha hb hc
  exact ⟨D,-a,-b,-c,hd,by linear_combination -eqn,hD,by simpa using ha,
    by simpa using hb,by simpa using hc⟩

public theorem exists_positive (k : ℤ) (hk : ¬(3:ℤ)∣k) :
    ∃ D : ℤ, 0<D ∧ ¬(3:ℤ)∣D ∧ D.natAbs≤10^462*(1+k.natAbs)^23 ∧
        IsSumOfThreeCubes (D^3*(3*k)) := by
  obtain ⟨D,a,b,c,hd,e,hD,_,_,_⟩ := hard k hk
  by_cases hp : 0<D
  · exact ⟨D,hp,hd,hD,a,b,c,by first | exact e | exact e.symm⟩
  have nz : D≠0 := fun z => hd (z ▸ dvd_zero _)
  refine ⟨-D,by omega,by simpa using hd,by simpa using hD,-a,-b,-c,?_⟩
  first | linear_combination -e | linear_combination e

#print axioms scaling
#print axioms hard
#print axioms exists_positive
end ThreeCubesResearch.BoundedThreeReturn

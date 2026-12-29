import Dec29ICNHallPath
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-! Both polynomial paths induce a bijection onto the classes above 3 modulo 9. -/
namespace ThreeCubesResearch.ICN.Hall

private def tail (p : Bool) (j : ℤ) :=
  if p then 1109*j + 16640*j^2 + 133120*j^3 + 599040*j^4 + 1437696*j^5 + 1437696*j^6
  else -(141995*j + 532480*j^2 + 1064960*j^3 + 1198080*j^4 + 718848*j^5 + 179712*j^6)

private theorem expand (p : Bool) (i : ℤ) :
    level p i = (if p then 840 else -425985) + 9*i + 27*tail p i := by
  cases p <;> simp [level, tail] <;> ring

private theorem tail_dvd (p : Bool) (i j : ℤ) : i-j ∣ tail p i-tail p j := by
  apply Int.modEq_iff_dvd.mp
  have h : j ≡ i [ZMOD i-j] := Int.modEq_iff_dvd.mpr (dvd_refl _)
  cases p <;> simp only [tail, Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat' first
      | exact h
      | exact Int.ModEq.refl _
      | apply Int.ModEq.neg
      | apply Int.ModEq.add
      | apply Int.ModEq.mul
      | apply Int.ModEq.pow

theorem difference (p : Bool) (i j : ℤ) :
    ∃ w : ℤ, level p i - level p j = 9 * ((1+3*w)*(i-j)) := by
  obtain ⟨w,hw⟩ := tail_dvd p i j
  refine ⟨w, ?_⟩
  rw [expand, expand]
  linear_combination 27*hw

theorem isometry (p : Bool) (i j : ℤ) (k : ℕ) :
    (3:ℤ)^(k+2) ∣ level p i - level p j ↔ (3:ℤ)^k ∣ i-j := by
  obtain ⟨w,hw⟩ := difference p i j
  rw [hw, show (3:ℤ)^(k+2) = 9*(3:ℤ)^k by ring,
    mul_dvd_mul_iff_left (by decide : (9:ℤ) ≠ 0)]
  have cop : IsCoprime (3:ℤ) (1+3*w) := ⟨-w,1,by ring⟩
  constructor
  · exact cop.pow_left.dvd_of_dvd_mul_left
  exact fun h => dvd_mul_of_dvd_right h _

def Hits (p : Bool) (n : ℤ) (k : ℕ) (j : ℤ) : Prop :=
  (3:ℤ)^(k+2) ∣ n - level p j

theorem congruent (p : Bool) (n i j : ℤ) (k : ℕ) (hi : Hits p n k i) :
    Hits p n k j ↔ (3:ℤ)^k ∣ i-j := by
  unfold Hits at *
  rw [← isometry p i j k]
  constructor
  · intro h
    simpa using dvd_sub h hi
  intro h
  simpa using dvd_add hi h

theorem lift (p : Bool) (n : ℤ) (hn : 9 ∣ n-3) (k : ℕ) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 3^k ∧ Hits p n k j := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,by decide,?_⟩
    cases p <;> norm_num [Hits,level] <;> omega
  | succ k ih =>
    obtain ⟨j,hj,lj,z,hz⟩ := ih
    let m := z % 3
    obtain ⟨w,hw⟩ := difference p (j+m*3^k) j
    have lm : 0 ≤ m := by unfold m; omega
    have um : m ≤ 2 := by unfold m; omega
    have hl := mul_le_mul_of_nonneg_right lm (by positivity : (0:ℤ) ≤ 3^k)
    have hu := mul_le_mul_of_nonneg_right um (by positivity : (0:ℤ) ≤ 3^k)
    refine ⟨j+m*3^k, by omega, by rw [pow_succ]; omega, z/3-w*m, ?_⟩
    have hm : z-m=3*(z/3) := by unfold m; omega
    linear_combination hz - hw + (3:ℤ)^(k+2)*hm

theorem unique (p : Bool) (n i j : ℤ) (k : ℕ) (hi : Hits p n k i)
    (hj : Hits p n k j) (ai : 0 ≤ i) (aj : 0 ≤ j) (bi : i < 3^k) (bj : j < 3^k) :
    i = j := by
  have e := (congruent p n i j k hi).mp hj
  have h : i ≡ j [ZMOD (3:ℤ)^k] := (Int.modEq_iff_dvd.mpr e).symm
  simpa [Int.ModEq, Int.emod_eq_of_lt ai bi, Int.emod_eq_of_lt aj bj] using h

theorem interval (p : Bool) (n : ℤ) (hn : 9 ∣ n-3) (k : ℕ) :
    ∃ j : ℤ, 3^k ≤ j ∧ j < 2*3^k ∧ Hits p n k j := by
  obtain ⟨j,hj,lj,hit⟩ := lift p n hn k
  refine ⟨j+3^k,by omega,by omega,(congruent p n j _ k hit).mpr ?_⟩
  exact ⟨-1,by ring⟩

#print axioms difference
#print axioms isometry
#print axioms congruent
#print axioms lift
#print axioms unique
#print axioms interval
end ThreeCubesResearch.ICN.Hall

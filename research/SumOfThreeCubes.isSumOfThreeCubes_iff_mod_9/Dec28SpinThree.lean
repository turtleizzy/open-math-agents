import Dec28SpinRegular

/-! An invertible determinant at three in all seven admissible classes. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {n : ℤ}

theorem one_at_three (h : n ≡ 1 [ZMOD 9]) (k : ℕ) :
    ∃ x : ℤ, (x:ZMod 3)=1 ∧ x^3 ≡ n [ZMOD 3^k] := by
  obtain ⟨r,hr⟩ := h.symm.dvd
  have hs : 3^((2:ℕ)*1+1) ∣ (1+3*r)^3-n := by
    refine ⟨r^2+r^3,?_⟩
    linear_combination -hr
  obtain ⟨x,hx,he⟩ := CubicPatch.cube_precision (d:=1) (s:=1)
    Nat.prime_three (by norm_num) (by norm_num) (a:=1+3*r) (by norm_num) hs k
  refine ⟨x,?_,Int.ModEq.symm (Int.modEq_iff_dvd.mpr
    (dvd_trans (pow_dvd_pow (3:ℤ) (by omega : k≤2*1+1+k)) he))⟩
  have ex : x ≡ 1 [ZMOD 3] := by
    have e : x ≡ 1+3*r [ZMOD 9] := by norm_num at hx; exact hx
    unfold Int.ModEq at e ⊢
    omega
  simpa using (ZMod.intCast_eq_intCast_iff x 1 3).mpr ex

theorem Clean.neg {m x y z : ℤ} (h : Clean (-n) m x y z) : Clean n m (-x) (-y) (-z) := by
  obtain ⟨b,hb⟩ := h.two
  refine ⟨?_,?_, -b,?_⟩
  · rw [show source (-x) (-y) (-z) = -source x y z by unfold source; ring]
    simpa using h.level.neg
  · rw [show denominator (-x) (-y) (-z) = denominator x y z by unfold denominator energy; ring]
    exact h.unit
  · rw [show (-x - -y + -z) * -b = (x-y+z)*b by ring]
    exact hb

private theorem positive_three (hn : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=3) (k : ℕ) :
    ∃ x y z : ℤ, Clean n (3^k) x y z := by
  rcases hn with h|h|h|h
  · obtain ⟨a,ha,he⟩ := one_at_three (n:=n+1) (by unfold Int.ModEq;omega) k
    refine ⟨0,a,-1,regular Nat.prime_three k ?_ ?_ ?_ ?_⟩
    · simpa [source,sub_eq_add_neg] using (he.sub (Int.ModEq.refl 1))
    all_goals simp [ha] <;> decide
  · obtain ⟨a,ha,he⟩ := one_at_three (n:=n) (by unfold Int.ModEq;omega) k
    refine ⟨a,0,0,regular Nat.prime_three k ?_ ?_ ?_ ?_⟩
    · simpa [source] using he
    all_goals simp [ha]
  · obtain ⟨a,ha,he⟩ := one_at_three (n:=n-1) (by unfold Int.ModEq;omega) k
    refine ⟨a,0,1,regular Nat.prime_three k ?_ ?_ ?_ ?_⟩
    · simpa [source] using (he.add (Int.ModEq.refl 1))
    all_goals simp [ha] <;> decide
  · obtain ⟨a,ha,he⟩ := one_at_three (n:=n-2) (by unfold Int.ModEq;omega) k
    refine ⟨a,1,1,regular Nat.prime_three k ?_ ?_ ?_ ?_⟩
    · rw [show source a 1 1=a^3+2 by unfold source;ring]
      simpa using (he.add (Int.ModEq.refl 2))
    all_goals simp [ha] <;> decide

theorem clean_three (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (k : ℕ) :
    ∃ x y z : ℤ, Clean n (3^k) x y z := by
  by_cases h : n%9=0 ∨ n%9=1 ∨ n%9=2 ∨ n%9=3
  · exact positive_three h k
  obtain ⟨x,y,z,c⟩ := positive_three (n:= -n) (by unfold Int.ModEq at hn; omega) k
  exact ⟨_,_,_,c.neg⟩

end ThreeCubesResearch.Spin

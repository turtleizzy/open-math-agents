import Dec29FiniteScales

/-! A finite set of congruence depths independent of the height and the target. -/
namespace ThreeCubesResearch.FiniteLift

def first (a : ℕ) := 12*a
def second (a : ℕ) := first a*512*a
def third (a : ℕ) := second a*512*a
def last (a : ℕ) := third a*3+4

def Test (a : ℕ) (n B : ℤ) : Prop :=
  ∃ T : ℕ → Tri, Row B n a (first a) (last a) T ∧
    Checkpoint B (first a) T ∧ Checkpoint B (second a) T

def Represented (n : ℤ) := ∃ x y z : ℤ, n=x^3+y^3+z^3

variable {n B : ℤ} {a : ℕ}

theorem of_F {p : Tri} (e : F p=n) : Represented n := ⟨p.x,p.y,p.z,e.symm⟩

theorem Test.sound (h : Test a n B) : Represented n := by
  obtain ⟨T,e,u,v⟩ := h
  by_cases nc : Noncube n
  · have g := e.recover (t:=third a) nc (le_refl _) (le_refl _) (le_refl _)
      (le_refl _) u v
    exact g.elim of_F (fun z => z.elim of_F of_F)
  unfold Noncube at nc
  push Not at nc
  obtain ⟨x,h⟩ := nc
  exact ⟨x,0,0,by simpa using h⟩

theorem const_test (p : Tri) (d : Small B 1 n) (b : Box B 1 p) (e : F p=n)
    (ha : 1 ≤ a) : Test a n B := by
  have t : 1 ≤ first a := Nat.le_trans (by decide : 1≤12) (Nat.le_mul_of_pos_right _ ha)
  have h : 1 ≤ second a := Nat.mul_pos (Nat.mul_pos t (by decide : 0 < 512)) ha
  refine ⟨fun _ => p,⟨d,ha,?_,?_,?_⟩,b.mono (Nat.mul_pos t (by decide : 0<72)),
    b.mono (Nat.mul_pos h (by decide : 0<72))⟩
  · exact fun _ l _ => b.mono (t.trans l)
  · exact fun _ _ _ _ _ => ⟨Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
  · intro j k _ _ _
    simp only [e,sub_self,dvd_zero]

theorem test_iff (n : ℤ) (ha : 1 ≤ a) :
    Represented n ↔ ∃ B : ℤ, Test a n B := by
  refine ⟨?_,fun ⟨_,t⟩ => t.sound⟩
  rintro ⟨x,y,z,e⟩
  let B := 10+|n| +|x| +|y| +|z|
  have hn := abs_nonneg n
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hz := abs_nonneg z
  have d : 10 ≤ B := by unfold B; omega
  refine ⟨B,const_test ⟨x,y,z⟩ ⟨d,?_⟩ ⟨⟨d,?_⟩,⟨d,?_⟩,⟨d,?_⟩⟩ e.symm ha⟩
  all_goals simp only [B,pow_one]; omega

theorem full_test (a : ℕ) (ha : 1 ≤ a) :
    (∀ n : ℤ, (∃ x y z : ℤ, n=x^3+y^3+z^3) ↔
      ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    (∀ n : ℤ, (∃ B : ℤ, Test a n B) ↔
      ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) := by
  simp_rw [←test_iff _ ha, Represented]

#print axioms Row.recover
#print axioms test_iff
#print axioms full_test

end ThreeCubesResearch.FiniteLift

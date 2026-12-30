import Dec30HAChordPair

/-! The two bounds cover complementary multiplicative regions, with equality assigned to the first. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice
variable {X Y Z : Vec} {U : ℕ → Vec}

def FirstRegion (E : ℤ) (q : ℕ) : Prop := part E q ^ 3 ≤ q^2

theorem region_iff (k : Cut E q g B) : FirstRegion E q ↔ B ≤ g^2 := by
  unfold FirstRegion
  rw [part_eq k,←k.eq,mul_pow,pow_succ' B 2]
  exact mul_le_mul_iff_left₀ (Nat.pow_pos k.bp)

theorem first_mul (p : 0 < q) (s : 0 < r) (x : FirstRegion E q)
    (y : FirstRegion E r) : FirstRegion E (q*r) := by
  unfold FirstRegion
  rw [part_mul E p s,mul_pow,mul_pow]
  exact Nat.mul_le_mul x y

theorem second_mul (p : 0 < q) (s : 0 < r) (x : ¬FirstRegion E q)
    (y : ¬FirstRegion E r) : ¬FirstRegion E (q*r) := by
  unfold FirstRegion at *
  rw [part_mul E p s,mul_pow,mul_pow]
  exact (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge x) (lt_of_not_ge y)).not_ge

theorem region_pow (p : 0 < q) (s : 0 < j) : FirstRegion E (q^j) ↔ FirstRegion E q := by
  induction j,s using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [pow_succ]
    exact ⟨fun z => by_contra fun h => second_mul (Nat.pow_pos p) p (mt ih.mp h) h z,
      fun z => first_mul (Nat.pow_pos p) p (ih.mpr z) z⟩

theorem cube_size {X : Vec} (c : 0 < C) (l : sz X ≤ C*q*g) (e : g^3 ≤ q) :
    sz X^3 ≤ C^3*(q:ℤ)^4 := by
  have r : (g:ℤ)^3 ≤ q := by exact_mod_cast e
  calc
    _ ≤ (C*q*g)^3 := pow_le_pow_left₀ (sz_nonneg X) l _
    _ = C^3*(q:ℤ)^3*g^3 := by ring
    _ ≤ C^3*(q:ℤ)^3*q := mul_le_mul_of_nonneg_left r (by positivity)
    _ = _ := by ring

theorem ChordPair.sizes (h : ChordPair n E C T U) (p : 0 < q) :
    (FirstRegion E q → sz (T q)^3 ≤ C^3*(q:ℤ)^4) ∧
    (¬FirstRegion E q → sz (U q)^3 ≤ C^3*(q:ℤ)^4) := by
  obtain ⟨g,B,k⟩ := cut E p
  obtain ⟨_,a,b⟩ := h.data q g B k
  rw [region_iff k]
  constructor
  · intro e
    have z : B.sqrt ≤ g := by
      simpa only [sq,Nat.sqrt_eq] using Nat.sqrt_le_sqrt e
    apply cube_size h.pos a
    rw [pow_succ' _ 2,←k.eq]
    exact Nat.mul_le_mul z (Nat.sqrt_le' _)
  intro e
  apply cube_size h.pos b
  rw [pow_succ' _ 2,←k.eq]
  exact Nat.mul_le_mul_left _ (le_of_not_ge e)

#print axioms region_pow
#print axioms ChordPair.sizes

end
end ThreeCubesResearch.HA

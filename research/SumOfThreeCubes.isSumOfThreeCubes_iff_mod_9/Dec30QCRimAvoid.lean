import Dec30QCRimReach

/-! The active support excludes the coordinate planes and the equal-coordinate planes at large depth. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Excludes (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) (B : Vec) :=
  ∀ q v i, Supported S q → v ≠ 0 → Seven.parallel q v (T q) → Box 2 i v →
    (2:ℤ)^(a+i) < q → dot B v ≠ 0

theorem excludes (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) (nz : B ≠ 0) : ∀ᶠ a in atTop, Excludes T S a B := by
  obtain ⟨K,k,h⟩ := plane_cap row s nc f nz
  filter_upwards [eventually_ge_atTop K.natAbs] with a ha
  intro q v i g z l b u t
  obtain ⟨x,y,d⟩ := dot_mod l t
  have w := bound_mod z k (h _ _ g y) d
  have e : K ≤ (2:ℤ)^a := (le_abs_self _).trans ((Local.fit Nat.prime_two K).mono ha).le
  rw [pow_add] at u
  exact u.not_ge (w.trans (mul_le_mul e b.size (sz_nonneg _) (by positivity)))

def Basic (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) :=
  ∀ q v i, Supported S q → v ≠ 0 → Seven.parallel q v (T q) → Box 2 i v →
    (2:ℤ)^(a+i) < q → Simple v

theorem basic (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) : ∀ᶠ a in atTop, Basic T S a := by
  have h : ∀ᶠ a in atTop, ∀ j : Fin 3, Excludes T S a (axis j) := by
    refine eventually_all.mpr fun j => excludes row s nc f ?_
    exact fun u => by simpa [axis] using congrFun u j
  have g : ∀ᶠ a in atTop, ∀ j k : Fin 3, j ≠ k → Excludes T S a (axis j-axis k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases eq : j=k
    · exact Eventually.of_forall fun _ v => (v eq).elim
    have nz : axis j-axis k ≠ 0 := fun u => by simpa [axis,eq] using congrFun u j
    filter_upwards [excludes row s nc f nz] with a v _
    exact v
  filter_upwards [h,g] with a t w
  intro q v i e z l b u
  constructor
  · intro j
    simpa only [axis_left] using t j q v i e z l b u
  intro j k y
  simpa only [MeshContact.dot_sub,axis_left,sub_ne_zero] using w j k y q v i e z l b u

#print axioms excludes
#print axioms basic
end
end Rim

end ThreeCubesResearch.QC

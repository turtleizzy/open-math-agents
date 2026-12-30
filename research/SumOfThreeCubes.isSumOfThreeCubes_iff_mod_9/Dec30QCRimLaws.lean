import Dec30QCRimAvoid

/-! Consolidating the estimates valid after one fixed initial scale. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Price (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) :=
  ∀ q v i, Supported S q → v ≠ 0 → Seven.parallel q v (T q) → Box 2 i v →
    Fit 2 (a+3*i) (dot v (T q))

theorem price (row : Row n T) (s : Slow 1 3 T) (S : Finset ℕ) :
    ∀ᶠ a in atTop, Price T S a := by
  obtain ⟨K,_,h⟩ := as_charge row s S
  filter_upwards [eventually_ge_atTop K.natAbs] with a ha
  intro q v i g z l b
  exact ⟨Nat.prime_two,(h q v g z l).trans
    (bounded ((Local.fit Nat.prime_two K).mono ha) b)⟩

structure Laws (n : ℤ) (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) : Prop where
  pos : 0 < a
  val : Fit 2 a n
  nc : ∀ z : ℤ, z^3 ≠ n
  flow : Flow T S a
  price : Price T S a
  basic : Basic T S a
  row : Row n T
  flat : Sparse T S a

theorem Laws.nn (e : Laws n T S a) : n ≠ 0 :=
  fun z => e.nc 0 (by simp [z])

theorem laws (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (j : ℕ) : ∃ a, j ≤ a ∧ Laws n T S a := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  obtain ⟨y,g⟩ := eventually_atTop.1
    (((flow row s S).and (price row s S)).and (basic row s nc f))
  obtain ⟨a,k,h⟩ := sparse row s no f (max (max y j) (n.natAbs+1))
  obtain ⟨⟨p,t⟩,w⟩ := g a (by omega)
  exact ⟨a,by omega,by omega,(Local.fit Nat.prime_two n).mono (by omega),nc,p,t,w,row,h⟩

theorem cube_mod (row : Row n T) (hq : 0 < q) :
    cube (T q) ≡ n [ZMOD (q:ℤ)^1] := by
  rw [pow_one]
  exact (Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
    (row.precise q hq))).symm

#print axioms laws
#print axioms cube_mod
end
end Rim

end ThreeCubesResearch.QC

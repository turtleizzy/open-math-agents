import Dec30LBActive

/-! The uniform conclusion for a critical row on a level without a signed representation. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {n : ℤ} {T : ℕ → Vec}
open DyadicCount RootBarrier

open QC SumOfThreeCubes
attribute [local instance] Rotor.threeSize

/-- The dimension-three approximation statement, uniform over the starting power. -/
def Spatial : Prop :=
  ∀ M s : ℕ, ∀ P, Profile M P → s.Prime → s.Coprime M → Sparks M s P

theorem Profile.reduce (h : Profile M P) (d : M ∣ N) (n : 0 < N) :
    Profile N P :=
  ⟨n,h.coherent,fun q p e => h.unit q p (e.of_dvd_right d)⟩

/-- Thin classes occur beyond any given bound and away from any finite prime set. -/
theorem thin_anywhere (plan : Planar) (space : Spatial)
    (row : Row n T) (slow : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (m : 0 < M) (c : 0 < C) (k : ℕ) :
    ∃ q : ℕ, k < q ∧ q.Coprime M ∧ Thin n C q (T q) := by
  have nz : n ≠ 0 := by intro e; exact no ⟨0,0,0,by simp [e]⟩
  let N := 3*n.natAbs*M
  have p : 0 < N := Nat.mul_pos (profile row nz).pos m
  have f := (profile row nz).reduce (dvd_mul_right ..) p
  obtain ⟨s,l,sp,a⟩ := active_above row slow no N
  have g := sp.coprime_iff_not_dvd.mpr fun h => l.not_ge (Nat.le_of_dvd p h)
  obtain ⟨Q,d,y,t,u⟩ := second plan (space _ _ _ f sp g) f sp g a
    (show 0 < 216*C by positivity) k
  obtain ⟨x,z⟩ := Nat.coprime_mul_iff_right.mp t
  have hi : k < s^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left sp.two_le _)
  exact ⟨Q,hi.trans_le (Nat.le_of_dvd y d),z,u.thin y x⟩

#print axioms thin_anywhere

end
end ThreeCubesResearch.LB

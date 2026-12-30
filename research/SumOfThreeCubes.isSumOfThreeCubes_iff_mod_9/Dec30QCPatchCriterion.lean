import Dec30QCPatchRank

/-! A signed representation is equivalent to a critical row with a single rational approximation of controlled height and finite precision. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

open SumOfThreeCubes

def Search (n : ℤ) : Prop :=
  ∃ (T : ℕ → Vec) (s d : ℕ) (D : ℤ) (A : Vec),
    Row n T ∧ 100000 ≤ s ∧ 10*n.natAbs^2 ≤ s^4 ∧
    (∀ q : ℕ, 2^(s^2) < q → sz (T q)^3 ≤ (s:ℤ)^4*q^4) ∧
    D ≠ 0 ∧ 0 < d ∧ d*D.natAbs ≤ 2^(s^2) ∧ sz A ≤ (2:ℤ)^(s^2) ∧
    Tests T D A d (s^76000)

theorem constant (w : IsSumOfThreeCubes n) : Search n := by
  obtain ⟨x,y,z,e⟩ := w
  let A : Vec := ![x,y,z]
  have ce : cube A=n := e.symm
  let s := 100000+10*n.natAbs^2+(sz A).natAbs
  have hs : 100000 ≤ s := by unfold s; omega
  have hp : 1 ≤ s := by omega
  have hl : sz A ≤ (s:ℤ) := by unfold s; omega
  have v : (1:ℤ) ≤ s := by exact_mod_cast hp
  refine ⟨fun _ => A,s,1,1,A,⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [ce]⟩,
    hs,?_,fun q h => ?_,by decide,by decide,?_,?_,fun m _ _ i => by simp⟩
  · exact (show 10*n.natAbs^2 ≤ s by unfold s; omega).trans (le_self_pow₀ hp (by decide))
  · have pq : (1:ℤ) ≤ q := by exact_mod_cast Nat.zero_lt_of_lt h
    exact ((pow_le_pow_left₀ (sz_nonneg _) hl 3).trans (pow_le_pow_right₀ v
      (by decide : 3 ≤ 4))).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pq))
  · simpa using (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=s^2))
  · exact hl.trans (by exact_mod_cast
      (le_self_pow₀ hp (by decide : (2:ℕ)≠0)).trans (Nat.lt_two_pow_self (n:=s^2)).le)

theorem represents (w : Search n) : IsSumOfThreeCubes n := by
  by_cases c : ∃ z : ℤ, z^3=n
  · obtain ⟨z,rfl⟩ := c
    exact ⟨z,0,0,by simp⟩
  obtain ⟨T,s,d,D,A,row,b,l,g,dn,dp,u,h,t⟩ := w
  obtain ⟨V,_,e⟩ := effective b (not_exists.mp c) row g l dn dp u h t
  exact ⟨V 0,V 1,V 2,e.symm⟩

theorem search_iff (n : ℤ) : IsSumOfThreeCubes n ↔ Search n := ⟨constant,represents⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Search n := by
  refine ⟨fun f n h => (search_iff n).mp ((f n).mpr h),?_⟩
  intro f n
  exact ⟨mod_9_of_isSumOfThreeCubes n,fun h => represents (f n h)⟩

#print axioms constant
#print axioms represents
#print axioms search_iff
#print axioms criterion

end
end Patch

end ThreeCubesResearch.QC

import Dec30QCPatchReduced

/-! A small rational center matching the compatible row to polynomial precision is necessarily integral. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

theorem Screen.integer {D : ℤ} {A : Vec} {d : ℕ} (s : Screen n T D A d X R Z) : ∃ V : Vec, A=D • V := by
  by_cases k : Axes.Reduced D A
  · have v := s.reduced k
    rcases (show D=1 ∨ D= -1 by omega) with h|h
    · exact ⟨A,by simp [h]⟩
    · exact ⟨-A,by simp [h]⟩
  unfold Axes.Reduced Axes.UnitAt at k
  push Not at k
  obtain ⟨p,hp,⟨t,w⟩,r⟩ := k
  choose V e using r
  have b := s.divide hp w e
  have lt : t.natAbs < D.natAbs := by
    rw [w,Int.natAbs_mul,Int.natAbs_natCast]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr b.dn)
  obtain ⟨U,u⟩ := Screen.integer b
  refine ⟨U,?_⟩
  ext i
  rw [e,w,u]
  simp [mul_assoc]
termination_by D.natAbs

theorem Screen.point (s : Screen n T D A d X R Z) : ∃ V : Vec, A=D • V ∧ cube V=n := by
  obtain ⟨V,v⟩ := s.integer
  refine ⟨V,v,mul_left_cancel₀ (pow_ne_zero 3 s.dn) ?_⟩
  simpa only [v,MeshSharp.cube_scale,mul_comm n] using s.level

set_option exponentiation.threshold 80000 in
theorem effective {s : ℕ} (hs : 100000 ≤ s) (nc : ∀ z : ℤ, z^3 ≠ n) (f : Row n T)
    (b : ∀ q : ℕ, 2^(s^2) < q → sz (T q)^3 ≤ (s:ℤ)^4*q^4)
    (l : 10*n.natAbs^2 ≤ s^4) (dn : D ≠ 0) (dp : 0 < d)
    (w : d*D.natAbs ≤ 2^(s^2)) (a : sz A ≤ (2:ℤ)^(s^2))
    (e : Tests T D A d (s^76000)) : ∃ V : Vec, A=D • V ∧ cube V=n := by
  apply Screen.point (d:=d) (T:=T) (X:=s^4) (R:=2^(s^2)) (Z:=(s^4)^200)
  refine ⟨frame hs,f,fun q hq => ?_,?_,?_,w,l,dp,dn,nc⟩
  · simpa using b q hq
  · rwa [← pow_mul,← pow_mul]
  · simpa using a

#print axioms Screen.integer
#print axioms Screen.point
#print axioms effective

end
end Patch

end ThreeCubesResearch.QC

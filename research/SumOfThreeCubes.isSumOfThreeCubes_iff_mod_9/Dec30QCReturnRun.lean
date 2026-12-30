import Dec30QCReturnFreeze

/-! A hypothetical tail of uniformly short observations cannot remain in any fixed rational plane. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Run (n : ℤ) (T : ℕ → Vec) (p a : ℕ) (B : ℕ → Vec) : Prop where
  free : Free T p
  guard : ∀ j, a ≤ j → Good n T p j
  short : ∀ j, a ≤ j → Thin T p j (B j)

variable {B : ℕ → Vec}

theorem Run.good (r : Run n T p a B) : Good n T p a := r.guard a le_rfl
theorem Run.start (r : Run n T p a B) : Thin T p a (B a) := r.short a le_rfl
theorem Run.after (r : Run n T p a B) (s : a ≤ i) : Run n T p i B :=
  ⟨r.free,fun j h => r.guard j (s.trans h),fun j h => r.short j (s.trans h)⟩

theorem Run.up (r : Run n T p a B) (s : a ≤ j) (e : j ≤ 10000000000*(a+1)) :
    Patch.Wave T a (p^j) (B j) := by
  apply (r.short _ s).wave r.good s
  have h := r.good.huge
  nlinarith

theorem Run.leave (r : Run n T p a B) (nz : V ≠ 0) (h : ∀ j, a ≤ j → dot V (B j)=0) :
    False := by
  obtain ⟨i,x⟩ := r.free V nz
  let j := a+3*i
  have l : a ≤ j := by unfold j;omega
  have g := r.good
  have u := (r.short j l).ann g.prime (h j l)
  have z := (deeper g.window.row g.prime (by unfold j;omega : i ≤ j)).polar V
  exact x ((dvd_sub_right ((pow_dvd_pow (p:ℤ)
    (by unfold j;omega : i ≤ j/3)).trans u)).mp z.symm.dvd)

theorem in_span (h : cross U V ≠ 0) (d : det U V W=0) (e : dot N U=0) (g : dot N V=0) :
    dot N W=0 := by
  obtain ⟨i,x⟩ := exists_coord h
  apply (mul_eq_zero.mp (show cross U V i * dot N W=0 from ?_)).resolve_left x
  rw [← MeshContact.dot_scale,decomposition d]
  rw [show ∀ u v : Vec, dot N (u+v)=dot N u+dot N v from fun u v => by
    simp [dot];ring,MeshContact.dot_scale,MeshContact.dot_scale,e,g]
  ring

#print axioms Run.leave
#print axioms in_span
end
end Return

end ThreeCubesResearch.QC

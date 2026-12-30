import Dec30QCReturnClash

/-! Avoiding a fixed integral plane for all sufficiently deep normal approximations. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter

def Free (T : ℕ → Vec) (p : ℕ) :=
  ∀ W : Vec, W ≠ 0 → ∃ j : ℕ, ¬ (p:ℤ)^j ∣ polar W (atDepth T p j)

def Avoid (T : ℕ → Vec) (p a : ℕ) (L : Vec) :=
  ∀ W R : Vec, dot R W=1 → Track p a W (atDepth T p a) → dot L W ≠ 0

theorem Free.avoid (f : Free T p) (row : Row n T) (hp : p.Prime) (h : V ≠ 0) :
    ∀ᶠ a in atTop, Avoid T p a V := by
  obtain ⟨j,e⟩ := f V h
  filter_upwards [eventually_ge_atTop j] with a l W R s u v
  apply e
  have r := (u.transfer (deeper row hp l).symm l).mult s
  have d := r.dot V
  rw [MeshContact.dot_scale,v,mul_zero] at d
  exact Int.modEq_zero_iff_dvd.mp d

theorem axis_left (i : Fin 3) (W : Vec) : dot (axis i) W=W i := by
  rw [← axis_dot i W]
  unfold dot
  ring

theorem Free.simple (f : Free T p) (row : Row n T) (hp : p.Prime) :
    ∀ᶠ a in atTop, ∀ W R : Vec, dot R W=1 → Track p a W (atDepth T p a) → Simple W := by
  have h : ∀ᶠ a in atTop, ∀ j : Fin 3, Avoid T p a (axis j) := by
    refine eventually_all.mpr fun j => f.avoid row hp ?_
    exact fun u => by simpa [axis] using congrFun u j
  have g : ∀ᶠ a in atTop, ∀ j k : Fin 3, j ≠ k → Avoid T p a (axis j-axis k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases eq : j=k
    · exact Eventually.of_forall fun _ v => (v eq).elim
    have nz : axis j-axis k ≠ 0 := fun u => by simpa [axis,eq] using congrFun u j
    filter_upwards [f.avoid row hp nz] with a v _
    exact v
  filter_upwards [h,g] with a h' g' W R t z
  constructor
  · intro j
    simpa only [axis_left] using h' j W R t z
  · intro j k s
    simpa only [MeshContact.dot_sub,axis_left,sub_ne_zero] using g' j k s W R t z

#print axioms Free.simple
end
end Return

end ThreeCubesResearch.QC

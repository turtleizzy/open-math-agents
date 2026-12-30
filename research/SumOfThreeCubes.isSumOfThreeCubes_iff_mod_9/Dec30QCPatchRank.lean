import Dec30QCPatchObservation
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! For a level lacking an integral point all sufficiently large strips have joint affine rank at most two. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ R Y M H r g h : ℕ}

open SumOfThreeCubes RootBarrier Filter

theorem Window.rigid (a : Window n T h) (e : Wave T h p U) (f : Wave T h q V)
    (g : Wave T h r W) :
    Concur n U V W (dot U (T p)) (dot V (T q)) (dot W (T r)) ∨
      (det U V W=0 ∧ center U V W (dot U (T p)) (dot V (T q)) (dot W (T r))=0) := by
  have m : 100000 ≤ h^2 := a.big.trans (le_self_pow₀ a.hp (by decide))
  have c : 10*n.natAbs^2 ≤ (h^2)^4 := a.cost.trans (by
    rw [← pow_mul]
    exact le_self_pow₀ a.hp (by decide))
  exact (e.signal a).rigid (f.signal a) (g.signal a) (frame m) a.allowance a.nc a.row c a.widen

theorem window (nc : ∀ z : ℤ, z^3 ≠ n) (row : Row n T) (s : Slow 1 3 T) :
    ∀ᶠ h in atTop, Window n T h := by
  obtain ⟨C,J,k⟩ := s
  filter_upwards [eventually_ge_atTop 100000, eventually_ge_atTop (10*n.natAbs^2),
    eventually_ge_atTop C.natAbs, eventually_ge_atTop J] with h b u v w
  refine ⟨b,row,fun q t => ?_,u,nc⟩
  have y : C ≤ (h:ℤ) := by omega
  exact (k q (w.trans_lt t)).trans (mul_le_mul_of_nonneg_right y (by positivity))

def Flat (T : ℕ → Vec) (h : ℕ) : Prop :=
  ∀ ⦃p q r : ℕ⦄ ⦃U V W : Vec⦄, Wave T h p U → Wave T h q V → Wave T h r W →
    det U V W=0 ∧ center U V W (dot U (T p)) (dot V (T q)) (dot W (T r))=0

theorem rank (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n) :
    ∀ᶠ h in atTop, Flat T h := by
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  filter_upwards [window nc row s] with h a
  intro p q r U V W e f g
  rcases a.rigid e f g with ⟨P,l,_⟩ | b
  · exact (no ⟨P 0,P 1,P 2,l.symm⟩).elim
  exact b

#print axioms Window.rigid
#print axioms rank

end
end Patch

end ThreeCubesResearch.QC

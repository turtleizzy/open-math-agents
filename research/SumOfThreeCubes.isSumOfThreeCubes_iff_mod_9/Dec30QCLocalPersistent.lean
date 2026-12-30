import Dec30QCLocalSplit

/-! Independent endpoints on every long interval propagate both the common tangent direction and the affine line. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

variable {B : ℕ → Vec}

def endpoint (i : ℕ) := 10000000000*i

def Meets (T B : ℕ → Vec) (p i : ℕ) (X : Vec) :=
  dot (B i) X=dot (B i) (atDepth T p i) ∧
  dot (B (endpoint i)) X=dot (B (endpoint i)) (atDepth T p (endpoint i))

theorem Walk.axis (r : Walk n T p a B) (s : a ≤ i) :
    dot (cross (B a) (B (endpoint a))) (B i)=0 := by
  let L := cross (B a) (B (endpoint a))
  have k (j : ℕ) (s : a ≤ j) : dot L (B j)=0 ∧ dot L (B (endpoint j))=0 := by
    induction j, s using Nat.le_induction with
    | base =>
      unfold L
      constructor <;> simp [cross,dot] <;> ring
    | succ j s ih =>
      have g := r.after s
      have d (m : ℕ) (l : j ≤ m) (u : m ≤ 10000000000*(j+1)) : dot L (B m)=0 :=
        in_span g.split (g.flat le_rfl (by omega)
          (by omega : j ≤ 10000000000*j) (by omega) l u).1 ih.1 ih.2
      exact ⟨d _ (by omega) (by omega),d _ (by unfold endpoint;omega) le_rfl⟩
  exact (k i s).1

theorem Walk.persist (r : Walk n T p a B) (s : a ≤ i)
    (e : Meets T B p i U) : Meets T B p a U := by
  induction i, s using Nat.le_induction with
  | base => exact e
  | succ i s ih =>
    have g := r.after s
    have h := r.good.huge
    have k (j : ℕ) (l : i ≤ j) (u : j ≤ 10000000000*(i+1)) :
        dot (B j) U=dot (B j) (atDepth T p j) := by
      obtain ⟨d,c⟩ := g.flat (by omega : i ≤ i+1) (by omega)
        (by unfold endpoint;omega : i ≤ endpoint (i+1)) le_rfl l u
      obtain ⟨x,y⟩ := e
      unfold atDepth at x y
      rw [← x,← y] at c
      exact center_unique (r.after (by omega : a ≤ i+1)).split d c
    exact ih ⟨k _ le_rfl (by omega),k _ (by unfold endpoint;omega) (by unfold endpoint;omega)⟩

theorem Walk.visit (r : Walk n T p a B) (s : a ≤ j) :
    ∃ i, j ≤ i ∧ Meets T B p a (atDepth T p i) := by
  obtain ⟨i,e⟩ := (r.after s).switch
    ⟨10000000000*j,by omega,le_rfl,(r.after s).split⟩
  have t := e.lo
  exact ⟨i+1,by omega,r.persist s ⟨e.charge le_rfl (by omega),
    e.charge (by unfold endpoint;omega) le_rfl⟩⟩

#print axioms Walk.persist
#print axioms Walk.visit
end
end Local

end ThreeCubesResearch.QC

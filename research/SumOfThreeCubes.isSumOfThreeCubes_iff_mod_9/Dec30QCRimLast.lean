import Dec30QCRimMeeting

/-! A fixed primitive normal reaches a last active modulus, and parallel observations cannot greatly outlast it. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Holds (T : ℕ → Vec) (S : Finset ℕ) (v : Vec) (q : ℕ) :=
  Supported S q ∧ Seven.parallel q v (T q)

theorem last (row : Row n T) (s : Slow 1 3 T) (nc : ∀ z : ℤ, z^3 ≠ n)
    (f : Active T S) (nz : v ≠ 0) (u : Holds T S v q) :
    ∃ r, Holds T S v r ∧ ∀ d, Holds T S v d → d ≤ r := by
  classical
  obtain ⟨B,b,y⟩ := Local.ann_exists v
  obtain ⟨K,k,h⟩ := plane_cap row s nc f b
  have e (d : ℕ) (t : Holds T S v d) : d ≤ (K*sz v).natAbs := by
    obtain ⟨x,z,c⟩ := dot_mod t.2 y
    have l := bound_mod nz k (h _ _ t.1 z) c
    omega
  exact ⟨Nat.findGreatest (Holds T S v) (K*sz v).natAbs,Nat.findGreatest_spec (e _ u) u,
    fun d w => Nat.le_findGreatest (e d w) w⟩

theorem down (row : Row n T) (u : Obs T S q i v) (j : dot R W=1) (p : cross v W=0) :
    ∃ d, Holds T S (n • W) d ∧ (q:ℤ) ≤ d*sz v := by
  have y := MeshContact.primitive_multiple j p
  let m := dot R v
  have mn : m ≠ 0 := fun e => u.nz (y.trans (by rw [show dot R v=0 from e,zero_smul]))
  have k : Seven.parallel q (m • W) (T q) := y ▸ u.line
  obtain ⟨d,l,b,w⟩ := strip row u.pos k mn
  have x : |m| ≤ sz v := by
    have t := sz_pos (MeshContact.dot_ne j)
    rw [y,sc_sz]
    exact le_mul_of_one_le_right (abs_nonneg _) t
  exact ⟨d,⟨u.support.down l,w⟩,b.trans (mul_le_mul_of_nonneg_left x (by positivity))⟩

structure Last (n : ℤ) (T : ℕ → Vec) (S : Finset ℕ) (r h : ℕ) (W : Vec) : Prop where
  unit : ∃ R, dot R W=1
  test : Obs T S r h (n • W)
  maximal : ∀ d, Holds T S (n • W) d → d ≤ r

theorem Last.bound (l : Last n T S r h W) (row : Row n T) (u : Obs T S q i v)
    (e : cross (n • W) v=0) : (q:ℤ) ≤ r*sz v := by
  rw [cross_smul] at e
  obtain ⟨d,k,y⟩ := down row u l.unit.choose_spec
    (flip_cross ((smul_eq_zero.mp e).resolve_left (left_ne_zero_of_smul l.test.nz)))
  exact y.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast l.maximal d k : (d:ℤ) ≤ r) (sz_nonneg _))

#print axioms last
#print axioms down
#print axioms Last.bound
end
end Rim

end ThreeCubesResearch.QC

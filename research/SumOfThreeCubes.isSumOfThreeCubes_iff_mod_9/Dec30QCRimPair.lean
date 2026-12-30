import Dec30QCRimLast

/-! A parallel pair yields a final modulus for a primitive normal at a known scale. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem terminal (e : Laws n T S a) (s : Slow 1 3 T) (f : Active T S)
    (u : Obs T S p h U) (w : Obs T S q i v) (y : cross U v=0) :
    ∃ W r, Last n T S r (a+h) W ∧ (q:ℤ) ≤ r*sz v := by
  obtain ⟨x,W,R,xp,eq,j⟩ := MeshSharp.primitive u.nz
  have wn := MeshContact.dot_ne j
  have z := smul_ne_zero e.nn wn
  have bw := u.box.cancel eq xp.ne'
  rw [eq,cross_smul] at y
  obtain ⟨d,k,l⟩ := down e.row w j (flip_cross ((smul_eq_zero.mp y).resolve_left xp.ne'))
  obtain ⟨r,t,g⟩ := last e.row s e.nc f z k
  refine ⟨W,r,⟨⟨R,j⟩,⟨t.1,z,t.2,bw.scale e.val⟩,g⟩,?_⟩
  exact l.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast g _ k : (d:ℤ) ≤ r) (sz_nonneg _))

theorem lower (u : Obs T S q i v) (h : (q:ℤ) ≤ r*sz v) (l : 2^(b+i) ≤ q) : 2^b ≤ r := by
  have low : (2:ℤ)^(b+i) ≤ q := by exact_mod_cast l
  rw [pow_add] at low
  have y := (low.trans h).trans (mul_le_mul_of_nonneg_left u.box.size (by positivity))
  exact_mod_cast le_of_mul_le_mul_right y (by positivity : 0 < (2:ℤ)^i)

theorem Last.gap (l : Last n T S r h W) (e : Laws n T S a)
    (u : Obs T S q i v) (hr : 2^g ≤ r) (tr : r < 2^(g+1)) (b : a ≤ h)
    (big : 10000*h+3*i < g)
    (low : 2^(g+1+i) ≤ q) (top : q ≤ 2^j) (high : a+3*h+j < g*2) : False := by
  have k := e.pos
  have d := meeting e l.test u hr low tr.le top b (by omega) (by omega) (by omega)
    high (by omega)
  exact tr.not_ge (lower u (l.bound e.row u d) low)

#print axioms terminal
#print axioms lower
#print axioms Last.gap
end
end Rim

end ThreeCubesResearch.QC

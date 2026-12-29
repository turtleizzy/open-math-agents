import Dec29QuadLiftShift

/-! Double precision and both compatibility classes at a single modulus. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n D E G B L M : ℤ} {A R U V : Vec}

theorem supported {k : ℕ} (d : B ∣ D^k) (h : IsCoprime D E) : IsCoprime B E :=
  IsCoprime.of_isCoprime_of_dvd_left h.pow_left d

theorem in_plane {a b c r s : ℤ} (p : Chord n D E A R)
    (w : Weights D E G B a b) (u : Pair A U V) :
    polar (mix 1 c (mix a b A R) (mix r s U V)) A=n*D^2 := by
  have h : polar A A=cube A := by unfold polar cube;ring
  rw [mix_polar,mix_polar,mix_polar,p.tangent,h,p.start,u.left,u.right]
  linear_combination n*D^2*w.eq

theorem Good.single (h : Good n D A) (p : Chord n D E A R) (g : 0< G) (b : 0< B)
    (dg : IsCoprime D G) {k : ℕ} (d : B∣D^k)
    (z : Box M A) (pair : Pair A U V) (u : Box L U) (v : Box L V)
    (x : B∣polar U R) (y : B∣polar V R) :
    ∃ T : Vec, Same G (D • T) A ∧ Same B (E • T) R ∧
      (G*B)^2∣cube T-n ∧ Box (M+G*B*L+G*B*L) T ∧ polar T A=n*D^2 := by
  have be := supported d p.cop
  have bg := supported d dg
  have en : E≠0 := fun t => h.not_dvd p.cop (t.symm ▸ dvd_zero D)
  have dn : D≠0 := by have := h.big;omega
  obtain ⟨a,w,r⟩ := weights g b en p.cop dg be bg
  obtain ⟨s,t,e⟩ := pair.reduce (h.nz 0) dn (mul_pos g b) (on_plane p r) z u v
  have i := two_places r dg be bg pair.left x
  have j := two_places r dg be bg pair.right y
  refine ⟨_,?_,?_,?_,e,in_plane p r pair⟩
  · exact preserves (dvd_mul_right G B) (at_start r A R)
  · exact preserves (dvd_mul_left B G) (at_stop r A R)
  · exact preserved (precision p r) (tangent_sum i j)

#print axioms supported
#print axioms Good.single

end ThreeCubesResearch.QuadLift

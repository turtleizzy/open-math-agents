import Dec30NXPair

/-! The nonvanishing condition and its behavior under a scalar change to the norm divisor. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

theorem conj_clip (n x : ℤ) (b : Eis) (h : Vec Eis) :
    let v := clip W (star W) x b (star b) (block (n:Eis) h (NormGrid.conj h))
    clip (star W) W x (star b) b (block (n:Eis) (NormGrid.conj h) h) = NormGrid.conj v := by
  apply Vec.ext <;>
    simp only [NormGrid.conj,clip,block,mul,adj,star_add,star_mul,star_sub,
      star_intCast,star_pow,star_star] <;> ring

theorem regular_clip (n x : ℤ) (b : Eis) (h : Vec Eis) :
    regular n x b h =
      modulus (clip W (star W) x b (star b) (block (n:Eis) h (NormGrid.conj h))) := by
  unfold regular visible
  rw [conj_clip n x b h]
  rfl

theorem regular_scale {n x : ℤ} {b r : Eis} {h : Vec Eis} (hr : r≠0)
    (act : regular n x b h≠0) : regular n x b (sc r h) ≠ 0 := by
  let t := r*(star r)^2
  have tn : t≠0 := mul_ne_zero hr (pow_ne_zero 2 (star_ne_zero.mpr hr))
  have f : block (n:Eis) (sc r h) (NormGrid.conj (sc r h)) =
      sc t (block (n:Eis) h (NormGrid.conj h)) := by
    apply Vec.ext <;> simp only [t,block,NormGrid.conj,mul,adj,sc,star_mul] <;> ring
  have g (v : Vec Eis) : clip W (star W) x b (star b) (sc t v) =
      sc t (clip W (star W) x b (star b) v) := by
    apply Vec.ext <;> simp only [clip,sc] <;> ring
  have k (v : Vec Eis) : modulus (sc t v) = (t*star t)^2 * modulus v := by
    simp only [modulus,sc,star_mul]
    rw [_root_.mul_comm (star v.r),_root_.mul_comm (star v.s),
      _root_.mul_comm (star v.t),gate_scale]
  rw [regular_clip] at act ⊢
  rw [f,g,k]
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero tn (star_ne_zero.mpr tn))) act

theorem transport {n x : ℤ} {b : Eis} {h g : Vec Eis}
    (hn : N (n:Eis) h≠0) (hg : regular n x b g≠0) :
    ∃ u, regular n x b (mul n h u)≠0 := by
  refine ⟨mul n (adj n h) g,?_⟩
  rw [←Factors.assoc,NormGrid.mul_comm (n:Eis) h,FX.Unitary.mul_adj]
  have r : mul (n:Eis) ⟨N (n:Eis) h,0,0⟩ g=sc (N (n:Eis) h) g := by
    apply Vec.ext <;> simp [mul,sc]
  rw [r]
  exact regular_scale hn hg

#print axioms regular_clip
#print axioms regular_scale
#print axioms transport

end ThreeCubesResearch.NX

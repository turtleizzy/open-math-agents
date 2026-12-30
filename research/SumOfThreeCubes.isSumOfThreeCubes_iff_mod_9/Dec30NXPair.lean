import Dec30NXDivide

/-! Clearing the cubic construction and passing to an integral isotropic flag. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R]

def visible (w t x b d n : R) (h g : Vec R) : R :=
  let L := clip w t x b d (block n h g)
  let K := clip t w x d b (block n g h)
  gate w t L.r L.s L.t K.r K.s K.t

def modulus (v : Vec Eis) :=
  gate W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t)

def regular (n x : ℤ) (b : Eis) (h : Vec Eis) :=
  visible W (star W) x b (star b) n h (NormGrid.conj h)

theorem paired {n x : ℤ} {b : Eis} {h v : Vec Eis}
    (e : clip W (star W) x b (star b) (block n h (NormGrid.conj h))
      = sc (b*star b) v) :
    clip (star W) W x (star b) b (block n (NormGrid.conj h) h) =
      sc (b*star b) (NormGrid.conj v) := by
  have q := congrArg NormGrid.conj e
  rw [← show NormGrid.conj (sc (b*star b) v)=sc (b*star b) (NormGrid.conj v) from by
    apply Vec.ext <;> simp [NormGrid.conj,sc,_root_.mul_comm]]
  rw [←q]
  apply Vec.ext <;>
    simp only [NormGrid.conj,clip,block,mul,adj,star_add,star_mul,star_sub,
      star_intCast,star_pow,star_star] <;> ring

theorem lift_flag {n x y z : ℤ} {b p : Eis} {h : Vec Eis}
    (level : (x:Eis)^3+(y+z:Eis)*b*star b=n)
    (db : (y:Eis)+W*z=b)
    (hh : star b ∣ ev (star W*x) h)
    (hn : N (n:Eis) h=star p*star b)
    (br : b≠0) (act : regular n x b h≠0) :
    ∃ v : Vec Eis, modulus v ≠ 0 ∧
      v.r*star v.r+v.s*star v.t+v.t*star v.s=0 ∧
      Edge W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t) x y z p := by
  have dd := congrArg star db
  simp only [star_add,star_mul,star_intCast] at dd
  rw [_root_.mul_comm (z:Eis)] at dd
  have hg : b ∣ ev (W*x) (NormGrid.conj h) := by
    obtain ⟨q,hq⟩ := hh
    refine ⟨star q,?_⟩
    have m := congrArg star hq
    simp only [ev,star_add,star_mul,star_intCast,star_pow,star_star] at m
    simp only [ev,NormGrid.conj]
    linear_combination m
  have eq : N (n:Eis) (NormGrid.conj h) = p*b := by
    rw [norm_conj,hn,star_mul,star_star,star_star,_root_.mul_comm]
  obtain ⟨v,e⟩ := divide_clip Wtrace Wnorm level hg hh
  have f := paired e
  have g : b*star b≠0 := mul_ne_zero br (star_ne_zero.mpr br)
  refine ⟨v,?_,?_,?_⟩
  · unfold regular visible at act
    rw [e,f] at act
    simp only [sc,NormGrid.conj,gate_scale] at act
    exact right_ne_zero_of_mul act
  · have iso := isotropic (x:=(x:Eis)) (b:=b) (d:=star b) Wtrace Wnorm
      (U:=block n h (NormGrid.conj h)) (V:=block n (NormGrid.conj h) h)
      (orth_block (n:Eis) h (NormGrid.conj h))
    rw [e,f] at iso
    exact iso_down g iso
  · have ad := adj_block (n:Eis) h (NormGrid.conj h)
    rw [eq] at ad
    have m := lifted Wtrace Wnorm level db dd ad
    rw [e,f,_root_.mul_assoc] at m
    exact Edge.down g m

#print axioms paired
#print axioms lift_flag

end ThreeCubesResearch.NX

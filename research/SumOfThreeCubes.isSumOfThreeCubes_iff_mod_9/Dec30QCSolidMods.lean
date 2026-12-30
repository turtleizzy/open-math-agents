import Dec30QCSolidLocal

/-! Transport of the local seed and its norm through coordinatewise reduction. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

theorem cast_eq {p : ℕ} {a b : ℤ} (h : (a:ZMod p)=(b:ZMod p)) :
    (a:E p)=(b:E p) := by apply QuadraticAlgebra.ext <;> simp [h]

theorem norm_mod {p : ℕ} {a b : Eis} (h : red p a=red p b) :
    (a.norm:ZMod p)=(b.norm:ZMod p) := by
  have r : (a.re:ZMod p)=(b.re:ZMod p) := congrArg re h
  have s : (a.im:ZMod p)=(b.im:ZMod p) := congrArg im h
  rw [norm_formula,norm_formula]
  push_cast
  rw [r,s]

theorem avoid_mod {p : ℕ} {a b : Eis} (h : red p a=red p b)
    (hb : ¬(p:ℤ) ∣ b.norm) : ¬(p:ℤ) ∣ a.norm := by
  intro e
  exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ((norm_mod h).symm.trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr e)))

namespace Seed
variable {p : ℕ} {r s t u₀ v₀ w₀ : ℤ}

theorem stable (β : Eis) (n x e k : ℤ)
    (hr : (r:ZMod p)=(u₀:ZMod p)) (hs : (s:ZMod p)=(v₀:ZMod p))
    (ht : (t:ZMod p)=(w₀:ZMod p)) :
    red p (coeff β n x e k r s t)=red p (coeff β n x e k u₀ v₀ w₀) := by
  simp only [coeff,u,v,map_mul,map_sub,map_add,map_pow,map_intCast,
    cast_eq hr,cast_eq hs,cast_eq ht]

theorem shape {β : Eis} (hm : (β.norm:ZMod 3)=1) (x k : ℤ)
    (hr : (r:ZMod 3)=0) (hs : (s:ZMod 3)=0) (ht : (t:ZMod 3)=1) :
    Shape (vector β x k r s t) k := by
  have a : (r:E 3)=0 := (cast_eq (hr.trans Int.cast_zero.symm)).trans Int.cast_zero
  have b : (s:E 3)=0 := (cast_eq (hs.trans Int.cast_zero.symm)).trans Int.cast_zero
  have c : (t:E 3)=1 := (cast_eq (ht.trans Int.cast_one.symm)).trans Int.cast_one
  have h : ρ β*ρ (star β)=1 := by rw [←map_mul,←NormGrid.norm_eis,map_intCast,cast_norm_one hm]
  constructor
  · simp [vector,u,a,b,c,h]
  · simp [vector,b]
  · simp only [vector,v,j,map_mul,map_intCast,map_sub,red_star W,c,mul_one,
      ←_root_.mul_assoc,h,one_mul]

theorem local_seed {x y z : ℤ}
    (hp : p.Prime) (hp3 : p ≠ 3) (h : Primitive x y z) (n k : ℤ) :
    ∃ r s : ℤ, ¬(p:ℤ) ∣ (coeff (beta y z) n x (y+z) k r s 0).norm := by
  by_cases hm : (p:ℤ) ∣ (beta y z).norm
  · obtain ⟨r,hr⟩ := good hp hp3 h hm
    refine ⟨r,1,?_⟩
    rw [formula]
    intro e
    exact hr ((dvd_add_left (dvd_mul_of_dvd_left hm _)).mp e)
  · refine ⟨1,0,?_⟩
    rw [first,map_pow]
    exact fun e => hm ((prime hp).dvd_of_dvd_pow e)

end Seed

#print axioms norm_mod
#print axioms Seed.stable
#print axioms Seed.shape
#print axioms Seed.local_seed

end Flag.Solid

end ThreeCubesResearch.QC

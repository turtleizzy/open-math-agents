import Dec30NXRegular

/-! An explicit sample at which both determinant factors are nonzero. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

def kappa (v : Vec Eis) : ℤ := (v.t*star v.s).re
def gamma (v : Vec Eis) : ℤ := v.t.norm-(v.r*star v.s).re-(v.r*star v.s).im

theorem modulus_formula (v : Vec Eis) :
    modulus v=((3*kappa v*gamma v : ℤ):Eis) := by
  have h₁ (u z : Eis) : (1-W)*u*star z+(1-star W)*star u*z =
       ((3*(u*star z).re : ℤ):Eis) := by
    apply QuadraticAlgebra.ext <;>
      simp [W,re_mul,im_mul,re_star,im_star] <;> ring
  have h₂ (u z : Eis) : W*u*star z+star W*star u*z =
      ((-(u*star z).re-(u*star z).im : ℤ):Eis) := by
    apply QuadraticAlgebra.ext <;>
      simp [W,re_mul,im_mul,re_star,im_star] <;> ring
  unfold modulus gate kappa gamma
  rw [h₁,add_assoc,h₂,←norm_eis]
  push_cast
  ring

def sample : Vec Eis := ⟨1,0,⟨2,4⟩⟩

theorem sample_block (n : ℤ) : block (n:Eis) sample (NormGrid.conj sample) =
    (⟨⟨1-24*n^2,-48*n^2⟩,⟨-24*n,0⟩,⟨4,8⟩⟩ : Vec Eis) := by
  apply Vec.ext <;> apply QuadraticAlgebra.ext <;>
    simp [block,sample,NormGrid.conj,mul,adj,star_mk,sq] <;> ring

theorem sample_good (n x : ℤ) {b : Eis} (hb : b≠0) : regular n x b sample≠0 := by
  rw [regular_clip,modulus_formula,sample_block]
  let v := clip W (star W) (x:Eis) b (star b)
    ⟨⟨1-24*n^2,-48*n^2⟩,⟨-24*n,0⟩,⟨4,8⟩⟩
  have s : v.s = ⟨4*b.norm,8*b.norm⟩ := by
    simp only [v,clip,←norm_eis]
    apply QuadraticAlgebra.ext <;> simp <;> ring
  have t : v.t = ⟨1-24*n^2+24*n*x-8*x^2,-48*n^2+24*n*x-4*x^2⟩ := by
    apply QuadraticAlgebra.ext <;> simp [v,clip,W,re_mul,im_mul,star_mk,sq] <;> ring
  have k : kappa v= -4*b.norm*(1+72*n^2-24*n*x) := by
    unfold kappa
    rw [s,t]
    simp [star_mk]
    ring
  have g : gamma v≠0 := by
    unfold gamma
    rw [s,t,norm_formula]
    simp [re_mul,im_mul,star_mk]
    ring_nf
    omega
  have a : kappa v≠0 := by
    rw [k]
    have aux (j : ℤ) : 1+3*j≠0 := by omega
    have u : 1+72*n^2-24*n*x≠0 := by
      rw [show 1+72*n^2-24*n*x=1+3*(24*n^2-8*n*x) by ring]
      exact aux _
    exact mul_ne_zero (mul_ne_zero (by decide) (norm_pos hb).ne') u
  exact Int.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) a) g)

#print axioms modulus_formula
#print axioms sample_block
#print axioms sample_good

end ThreeCubesResearch.NX

import Dec29TensorFieldDiagonal
import Dec29TensorFieldTransfer

/-! The two universal cubic forms become a sum of three cubes over one fixed extension. -/
namespace ThreeCubesResearch.TensorField

open Polynomial
noncomputable section

local instance : CharZero L := charZero_of_injective_ringHom ι.injective

def ρ : L := AdjoinRoot.root (X^3-C (3:K))

theorem rho_cube : ρ^3=3 := by
  have h := AdjoinRoot.mk_self (f:=X^3-C (3:K))
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  change ρ^3-ι 3=0 at h
  rw [map_ofNat ι] at h
  exact sub_eq_zero.mp h

theorem ratios {R : Type*} [Field R] [CharZero R] {x y z s : R}
    (h : (1-y)*x^3= -3*(1-z) ∧ (1-z)*y^3= -3*(1-x)) (hs : s^3=3) :
    (1-y)*(-x/s)^3=1-z ∧ (1-y)*(x*y/s^2)^3=1-x := by
  have ha : s≠0 := by rintro rfl;norm_num at hs
  constructor
  · rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ ha),hs]
    linear_combination -h.1
  rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ (pow_ne_zero 2 ha)),
    ← pow_mul,show 2*3=3*2 by decide,pow_mul,hs]
  linear_combination y^3*h.1-3*h.2

theorem split (a b c : L) :
    let x := ι α
    let y := ι (σ α)
    let z := ι (σ (σ α))
    (a+b*x+c*(x-z))^3+(-x/ρ*(a+b*y+c*(y-x)))^3+
      (x*y/ρ^2*(a+b*z+c*(z-y)))^3=9*form a b c/ι u := by
  intro x y z
  have hx : x^3-3*x^2+3=0 := by simpa only [x,map_sub,map_add,map_mul,map_pow,map_ofNat ι,map_zero] using congrArg ι root_eq
  have hy : y=x^2-2*x := by simp only [y,x,sigma_root,map_pow,map_sub,map_mul,map_ofNat ι]
  have hz : z=3+x-x^2 := by unfold z x;rw [sigma_twice,map_sub,map_add,map_pow,map_ofNat ι]
  have hu : ι u=1-y := by unfold y;rw [sigma_root];simp only [u,map_sub,map_pow,map_mul,map_add,map_ofNat ι,map_one];ring
  obtain ⟨h1,h2⟩ := ratios (weights hx hy hz) rho_cube
  rw [eq_div_iff iu_ne,mul_comm,hu,mul_pow (-x/ρ),mul_pow (x*y/ρ^2)]
  linear_combination (a+b*y+c*(y-x))^3*h1+(a+b*z+c*(z-y))^3*h2+diagonal hx hy hz a b c

#print axioms rho_cube
#print axioms ratios
#print axioms split
end

end ThreeCubesResearch.TensorField

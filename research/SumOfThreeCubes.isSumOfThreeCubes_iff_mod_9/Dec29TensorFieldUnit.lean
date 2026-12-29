import Dec29TensorFieldGround

/-! The diagonal weight is not rational modulo cubes. -/
namespace ThreeCubesResearch.TensorField

noncomputable section

def u : K := 1+2*α-α^2

theorem shift : α^3*u= -3*σ u := by
  have he : u=1-σ α := by rw [sigma_root];unfold u;ring
  rw [he,map_sub,map_one,sigma_twice,sigma_root]
  linear_combination (-α^2-α-2)*root_eq

theorem u_ne : u≠0 := by
  have h : u*(1-α)*(α^2-α-2)=1 := by
    unfold u
    linear_combination (α^2-α-1)*root_eq
  intro hz
  simp [hz] at h

theorem unit_not_scaled {q : ℚ} (hq : q≠0) (r : K) : r^3 ≠ q*u := by
  intro h
  have hr : r≠0 := by
    intro he
    rw [he,zero_pow (by decide : 3≠0)] at h
    exact (mul_ne_zero (by exact_mod_cast hq) u_ne) h.symm
  have hσ : σ r≠0 := (map_ne_zero_iff σ σ.injective).mpr hr
  apply three (-(α*r)/(σ r))
  rw [div_pow,div_eq_iff (pow_ne_zero _ hσ),← map_pow,(show Odd 3 by decide).neg_pow,mul_pow,
    h,map_mul,map_ratCast]
  linear_combination -(q:K)*shift

theorem sq_not_scaled {q : ℚ} (hq : q≠0) (r : K) : r^3 ≠ q*u^2 := by
  intro h
  apply unit_not_scaled (pow_ne_zero 2 hq) (r^2/u)
  rw [div_pow,div_eq_iff (pow_ne_zero _ u_ne),← pow_mul,show 2*3=3*2 by decide,pow_mul,h]
  push_cast
  ring

#print axioms shift
#print axioms u_ne
#print axioms unit_not_scaled
#print axioms sq_not_scaled
end

end ThreeCubesResearch.TensorField

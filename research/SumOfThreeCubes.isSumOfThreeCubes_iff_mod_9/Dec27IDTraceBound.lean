import Dec27IDTraceDet

/-! Size and congruence restrictions on successful transfers. -/
namespace ThreeCubesResearch.IDTrace
open EisensteinResidual QuadraticAlgebra

variable {n x A R P g h H p T : ℤ} {U C D : Eis}

theorem Data.value (u : Data n x A R P U C) :
    (3*P+1)*A=n*R^3-P^3 := by
  have h : (angle P R x).norm=C.norm*R^3 := by rw [u.image,map_mul,map_pow,u.power,mul_comm]
  have he := angle_norm P R x
  rw [h] at he
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -A*he-4*R^3*u.factor-4*(P^2+P*x*R+x^2*R^2)*u.base

theorem Data.form (u : Data n x A R P U C)
    (hg : (U^3*star D).re=g) (hh : (U^3*star D).im=h) (hH : D.norm=H) :
    g^2-g*h+h^2=R^3*H := by
  have he : (U^3*star D).norm=R^3*H := by rw [map_mul,map_pow,QuadraticAlgebra.norm_star,u.power,hH]
  rwa [norm_formula,hg,hh] at he

theorem determinant_identity (he : g^2-g*h+h^2=R^3*H)
    (hk : A*T=H*((2*g-h)*p-g-h)) :
    (A*T)^2+3*(H*(g+h*p-h))^2=4*(p^2-p+1)*R^3*H^3 := by
  rw [hk]
  linear_combination 4*(p^2-p+1)*H^2*he

theorem cubic_relation (hv : p*A=n*R^3-P^3)
    (hp : p=3*P+1) (hk : A*det R H g=H*((2*g-h)*p-g-h)) :
    (27*n*R^3+1)*det R H g=p*(det R H g*p^2-3*X₀ R H g h*p+3*(R^3-9*H*h)) := by
  subst p
  unfold det X₀ at *
  linear_combination -27*(R^3+9*H*g)*hv+27*(3*P+1)*hk

theorem Data.bound (u : Data n x A R P U C) (hn : 1<n)
    (e : proj ((U^3+radial D)*C)=1) (hg : (U^3*star D).re=g)
    (hh : (U^3*star D).im=h) (hH : D.norm=H) :
    (n-1)^2*R^3*(det R H g)^2<4*(3*P+1)^4*H^3 := by
  let p := 3*P+1
  let T := det R H g
  have hp : 1<p := by dsimp [p];have := u.rank.1;omega
  have hp0 := u.rank.1
  have hr := u.rank.2
  have hr0 := hp0.trans hr
  have hT : T≠0 := det_ne u.unit _ _
  have hH0 : 0≤H := hH ▸ EisensteinResidual.norm_nonneg D
  have hL : (n-1)*R^3<p*A := by
    rw [show p*A=n*R^3-P^3 from u.value]
    linarith [pow_lt_pow_left₀ hr hp0.le (by decide : 3≠0)]
  have hn0 : 0<n-1 := by omega
  have hM := pow_lt_pow_left₀ hL (by positivity) (by decide : 2≠0)
  have hK := determinant_identity (p:=p) (u.form hg hh hH) (u.key e hg hh hH)
  change (A*T)^2+3*(H*(g+h*p-h))^2=4*(p^2-p+1)*R^3*H^3 at hK
  have hB : (A*T)^2 ≤ 4*p^2*R^3*H^3 := by
    have := mul_nonneg (show 0≤p-1 by omega) (show 0≤R^3*H^3 by positivity)
    nlinarith [sq_nonneg (H*(g+h*p-h))]
  apply lt_of_mul_lt_mul_right _ (show 0≤R^3 by positivity)
  have hd := mul_lt_mul_of_pos_right hM (sq_pos_of_ne_zero hT)
  have hd' := mul_le_mul_of_nonneg_left hB (sq_nonneg p)
  change (n-1)^2*R^3*T^2*R^3<4*p^4*H^3*R^3
  nlinarith

#print axioms cubic_relation
#print axioms Data.bound
end ThreeCubesResearch.IDTrace

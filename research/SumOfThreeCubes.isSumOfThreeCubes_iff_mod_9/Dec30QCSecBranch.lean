import Dec30QCBoxBranch
import Dec30SecFiber

/-! Global exclusion of the exceptional branch of the rotated-secant inverse. -/
namespace ThreeCubesResearch.QC

open SecantMap

set_option maxHeartbeats 550000

theorem coeff_ne {m n b g s : ℚ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : m+n ≠ 0) (hs : s ≠ 0)
    (hg : eqG n m b g = 0) (hw : eqS n m b g s = 0) :
    coeff n m b s ≠ 0 := by
  intro hc
  unfold coeff at hc
  unfold eqG at hg
  unfold eqS at hw
  have hb : b ≠ 0 := by
    intro h
    simp [h,hn,hp] at hc
  let u := (b*s-m-2*n)/b
  let v := (u-g)*g
  have hu : b*u=b*s-m-2*n := by unfold u;field_simp
  have hD : (b*u)^2=m^2+m*n+n^2 := by rw [hu];linear_combination hc
  have hu' : u ≠ 0 := by
    intro h
    rw [h] at hD
    nlinarith [sq_nonneg (m+n),sq_pos_of_ne_zero hn,sq_nonneg m]
  have hv : u^2-3*b-v=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero hs (pow_ne_zero 2 hb))
    unfold v
    linear_combination s*hD-s*b*g*hu-hw-g*hc
  have he : m-n = u*v := by
    unfold v at hv ⊢
    linear_combination hg-g*hv
  have h : u^6-2*u^4*v-8*u^2*v^2+27*m*u*v-27*m^2=0 := by
    linear_combination 9*hD + u^2*(u^2-v+3*b)*hv - 9*(2*m+n-u*v)*he
  exact hp ((Box.exclude hm hu' (g:=g) rfl he h).resolve_left hn)

theorem inverse_unique {m n b s l : ℚ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hp : m+n ≠ 0) (hs : s ≠ 0) {g : ℚ} (hg : Param n m b g s l) :
    g=inverse n m b s l := by
  obtain ⟨he,hw,_⟩ := param_iff.mp hg
  exact unique (coeff_ne hm hn hp hs he hw) hg

#print axioms coeff_ne
#print axioms inverse_unique

end ThreeCubesResearch.QC

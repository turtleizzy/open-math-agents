import Dec30NXLine

/-! The arithmetic of the primitive direction, including the divisibility of the smaller determinant factor. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

structure StepDiv (v : Vec Eis) (g t : ℤ) : Prop where
  x : g ∣ t*big v
  y : g ∣ t*(pairProd v).re
  z : g ∣ t*(pairProd v).im
  e : g ∣ t*v.t.norm

theorem project_div {v : Vec Eis} {X Y : Row} (h : Projects v X Y) :
    StepDiv v (gamma v) X.defect := by
  have a := congrArg Row.x h
  have b := congrArg (fun Z => Z.d.im) h
  have c := congrArg (fun Z => Z.d.re) h
  have e := congrArg Row.e h
  simp [merge,step,W,re_mul,im_mul,im_star,re_star] at a b c e
  constructor
  · exact ⟨Y.x-X.x,by linear_combination a⟩
  · exact ⟨X.d.im-Y.d.im,by linear_combination -b⟩
  · exact ⟨X.d.re-Y.d.re,by linear_combination -c⟩
  · exact ⟨X.e-Y.e,by linear_combination -e⟩

theorem StepDiv.small {v : Vec Eis} {g t : ℤ} (h : StepDiv v g t) (u : zeroLine v) :
    g ∣ t*kappa v := by
  obtain ⟨x,hx⟩ := h.x
  obtain ⟨y,hy⟩ := h.y
  obtain ⟨z,hz⟩ := h.z
  obtain ⟨e,he⟩ := h.e
  have n := near_norm u
  rw [norm_formula (pairProd v)] at n
  have q : (t*kappa v)^3=(t*big v)^3-
      t*v.t.norm*((t*(pairProd v).re)^2-t*(pairProd v).re*(t*(pairProd v).im)+
        (t*(pairProd v).im)^2) := by
    linear_combination -t^3*n
  apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
  rw [q,hx,hy,hz,he]
  exact ⟨x^3-e*(y^2-y*z+z^2),by ring⟩

theorem StepDiv.pair {v : Vec Eis} {g t : ℤ} (h : StepDiv v g t) :
    (g:Eis) ∣ t*pairProd v := by
  obtain ⟨a,ha⟩ := h.y
  obtain ⟨b,hb⟩ := h.z
  refine ⟨⟨a,b⟩,?_⟩
  apply QuadraticAlgebra.ext <;> simp [re_mul,im_mul,ha,hb]

theorem star_dvd {g t : ℤ} {q : Eis} (h : (g:Eis) ∣ t*q) : (g:Eis) ∣ t*star q := by
  obtain ⟨a,ha⟩ := h
  refine ⟨star a,?_⟩
  have e := congrArg star ha
  simp only [star_mul,star_intCast] at e
  linear_combination e

theorem StepDiv.prod {v : Vec Eis} {g t : ℤ} (h : StepDiv v g t) (u : zeroLine v) :
    (g:Eis) ∣ t*(v.r*star v.r) ∧ (g:Eis) ∣ t*(v.t*star v.t) ∧
    (g:Eis) ∣ t*(v.r*star v.s) ∧ (g:Eis) ∣ t*(v.s*star v.r) ∧
    (g:Eis) ∣ t*(v.t*star v.s) ∧ (g:Eis) ∣ t*(v.s*star v.t) := by
  obtain ⟨a,ha⟩ := h.x
  obtain ⟨b,hb⟩ := h.small u
  have f : g ∣ t*v.r.norm := by
    unfold big at ha
    exact ⟨a-b,by linear_combination ha-hb⟩
  have j : (g:Eis) ∣ t*(v.t*star v.s) := by
    rw [pair_aligned u]
    refine ⟨W*a-star W*b,?_⟩
    have e : (t:Eis)*big v=g*(a:Eis) := by exact_mod_cast ha
    have l : (t:Eis)*kappa v=g*(b:Eis) := by exact_mod_cast hb
    linear_combination W*e-star W*l
  refine ⟨?_,?_,h.pair,?_,j,?_⟩
  · rw [←norm_eis,←Int.cast_mul]
    exact map_dvd (Int.castRingHom Eis) f
  · rw [←norm_eis,←Int.cast_mul]
    exact map_dvd (Int.castRingHom Eis) h.e
  · simpa [pairProd,star_mul] using star_dvd h.pair
  · simpa [star_mul] using star_dvd j

#print axioms project_div
#print axioms StepDiv.small
#print axioms StepDiv.prod

end ThreeCubesResearch.NX

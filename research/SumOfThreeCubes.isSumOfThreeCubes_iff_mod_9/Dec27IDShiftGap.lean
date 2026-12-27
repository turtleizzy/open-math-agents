import Mathlib

/-! A nonintegral limiting gap rules out simultaneous squares two steps apart. -/
namespace ThreeCubesResearch.IDShift
open Filter Topology

noncomputable section

def gap (x y z w : ℝ) := ((x*z-y^2)/w)/(Real.sqrt (x/w*(z/w))+y/w)

theorem integral_gap {x y z : ℤ} {w : ℝ} (hw : 0<w) (hy : 0<(y:ℝ))
    (h : IsSquare (x*z)) : ∃ k : ℤ, gap x y z w=k := by
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp h
  have he : (x:ℝ)*z=(a:ℝ)^2 := by exact_mod_cast ha
  have hs : Real.sqrt ((x:ℝ)/w*(z/w))= |(a:ℝ)|/w := by
    rw [div_mul_div_comm,he,←sq,←div_pow,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos hw]
  refine ⟨|a|-y,?_⟩
  unfold gap
  rw [hs,he];push_cast
  have hn : |(a:ℝ)|/w+(y:ℝ)/w≠0 := by positivity
  apply (div_eq_iff hn).mpr
  field_simp
  nlinarith [sq_abs (a:ℝ)]

private theorem nointegers {a : ℝ} {g : ℕ → ℝ} (h : Tendsto g atTop (𝓝 a))
    (hn : ∀ z : ℤ, a≠z) : ∀ᶠ i in atTop, ∀ z : ℤ, g i≠z := by
  have hl : (⌊a⌋:ℝ)<a := lt_of_le_of_ne (Int.floor_le a) (hn _).symm
  filter_upwards [h.eventually (lt_mem_nhds hl),h.eventually (gt_mem_nhds (Int.lt_floor_add_one a))] with i hi hj
  intro z hz
  rw [hz] at hi hj
  have h1 : ⌊a⌋<z := by exact_mod_cast hi
  have h2 : z<⌊a⌋+1 := by exact_mod_cast hj
  omega

private theorem gap_limit {W X Y Z : ℕ → ℝ} {a ε : ℝ} (he : 0<ε)
    (hw : Tendsto W atTop atTop) (hp : ∀ k, 0<W k)
    (hx : Tendsto (fun k => X k-W k) atTop (𝓝 a))
    (hy : Tendsto (fun k => Y k-W k*ε) atTop (𝓝 a))
    (hz : Tendsto (fun k => Z k-W k*ε^2) atTop (𝓝 a)) :
    Tendsto (fun k => gap (X k) (Y k) (Z k) (W k)) atTop (𝓝 (a*(ε-1)^2/(2*ε))) := by
  have ratio {X : ℕ → ℝ} {v : ℝ} (ht : Tendsto (fun k => X k-W k*v) atTop (𝓝 a)) :
      Tendsto (fun k => X k/W k) atTop (𝓝 v) := by
    convert (ht.div_atTop hw).add (tendsto_const_nhds (x:=v)) using 2
    · rename_i k
      have hw' := hp k
      field_simp
      ring
    · simp
  have ux := ratio (X:=X) (v:=1) (by simpa using hx)
  have uy := ratio hy
  have uz := ratio hz
  have du := ((ux.mul uz).sqrt).add uy
  rw [one_mul,Real.sqrt_sq he.le,←two_mul] at du
  have num : Tendsto (fun k => (X k*Z k-(Y k)^2)/W k) atTop (𝓝 (a*(ε-1)^2)) := by
    convert (((hx.mul_const (ε^2)).add hz).sub (hy.mul_const (2*ε))).add
      (((hx.mul hz).sub (hy.pow 2)).div_atTop hw) using 2
    · rename_i k
      have hw' := hp k
      field_simp
      ring
    · ring
  exact num.div du (by positivity)

theorem square_gap_stride {j : ℕ} {D : ℕ → ℤ} {C a ε : ℝ} (hC : 0<C) (he : 1<ε)
    (ha : ∀ z : ℤ, a*(ε^j-1)^2/(2*ε^j)≠z)
    (h : Tendsto (fun k => (D k:ℝ)-C*ε^k) atTop (𝓝 a)) :
    ∀ᶠ k in atTop, ¬ IsSquare (D k*D (k+j*2)) := by
  have he' : 0<ε := by linarith
  have hw : Tendsto (fun k : ℕ => C*ε^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt he).const_mul_atTop hC
  have h1 : Tendsto (fun k => (D (k+j):ℝ)-C*ε^k*ε^j) atTop (𝓝 a) := by
    simpa [Function.comp_def,pow_add,mul_assoc] using (h.comp (tendsto_add_atTop_nat j))
  have h2 : Tendsto (fun k => (D (k+j*2):ℝ)-C*ε^k*(ε^j)^2) atTop (𝓝 a) := by
    simpa [Function.comp_def,pow_add,pow_mul,mul_assoc] using (h.comp (tendsto_add_atTop_nat (j*2)))
  have ht := gap_limit (pow_pos he' j) hw (fun k => by positivity) h h1 h2
  have pos : Tendsto (fun k => (D k:ℝ)) atTop atTop := by
    simpa only [sub_add_cancel] using h.add_atTop hw
  filter_upwards [nointegers ht ha,
    (pos.comp (tendsto_add_atTop_nat j)).eventually (eventually_gt_atTop 0)] with k hk hy
  intro hs
  obtain ⟨z,hz⟩ := integral_gap (y:=D (k+j)) (w:=C*ε^k) (by positivity) hy hs
  exact hk z hz

theorem square_gap {D : ℕ → ℤ} {C a ε : ℝ} (hC : 0<C) (he : 1<ε)
    (ha : ∀ z : ℤ, a*(ε-1)^2/(2*ε)≠z)
    (h : Tendsto (fun k => (D k:ℝ)-C*ε^k) atTop (𝓝 a)) :
    ∀ᶠ k in atTop, ¬ IsSquare (D k*D (k+2)) := by
  simpa using square_gap_stride (j:=1) hC he (by simpa using ha) h

#print axioms square_gap_stride
#print axioms integral_gap
#print axioms square_gap

end
end ThreeCubesResearch.IDShift

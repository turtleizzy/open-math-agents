import Dec27CubicPellForm

/-! Bounding the other two conjugates and finding infinitely many triples of one norm. -/

namespace ThreeCubesResearch.ReciprocalPlane

private theorem quad_le {u v w b : ℝ} (hu : |u|≤b) (hv : |v|≤b) (hw : |w|≤b) :
    |u^2+v^2+w^2-u*v-u*w-v*w|≤6*b^2 := by
  have hp : 0 ≤ u^2+v^2+w^2-u*v-u*w-v*w := by
    nlinarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]
  rw [abs_of_nonneg hp]
  have hu' := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
  have hv' := sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2
  have hw' := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
  nlinarith [sq_nonneg (u+v),sq_nonneg (u+w),sq_nonneg (v+w)]

private theorem norm_bound {N x r s t : ℝ} (hn : 1≤N) (hs : |s|≤N) (ht : |t|≤N)
    (h : |r+s*x+t*x^2| * N^2≤1) :
    |norm (x^3) r s t|≤6*(1+|x|+|x^2|)^2 := by
  let B := 1+|x|+|x^2|
  have h1 : |r+s*x+t*x^2| ≤ 1 :=
    le_trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hn)) h
  have h2 : |s*x|≤N*|x| := by rw [abs_mul];gcongr
  have h3 : |t*x^2|≤N*|x^2| := by rw [abs_mul];gcongr
  have h4 : |r|≤N*B := by
    have hr := abs_add_three (r+s*x+t*x^2) (-(s*x)) (-(t*x^2))
    rw [show r+s*x+t*x^2+ -(s*x)+ -(t*x^2)=r by ring,abs_neg,abs_neg] at hr
    unfold B
    linarith
  have h5 : |s*x|≤N*B := by
    unfold B
    linarith [abs_nonneg (t*x^2)]
  have h6 : |t*x^2|≤N*B := by
    unfold B
    linarith [abs_nonneg (s*x)]
  rw [real_factor,abs_mul]
  calc
    _ ≤ |r+s*x+t*x^2| * (6*(N*B)^2) :=
      mul_le_mul_of_nonneg_left (quad_le h4 h5 h6) (abs_nonneg _)
    _ = (|r+s*x+t*x^2| * N^2)*(6*B^2) := by ring
    _ ≤ 6*B^2 := mul_le_of_le_one_left (by positivity) h

def size (d : ℤ) (u : ℤ × ℤ × ℤ) : ℤ := norm d u.1 u.2.1 u.2.2

private theorem bounded_values {d : ℤ} (hd : Noncube d) :
    ∃ M : ℤ, {u | size d u ≠ 0 ∧ |size d u|<M}.Infinite := by
  let x := Real.nthRoot 3 d
  have hx : x^3=(d:ℝ) := Real.pow_nthRoot _ (.inr (by decide))
  let f : ℤ × ℤ × ℤ → ℝ := fun u => |(u.1:ℝ)+u.2.1*x+u.2.2*x^2|
  obtain ⟨M,hM⟩ := exists_int_gt (6*(1+|x|+|x^2|)^2)
  let D := {u | size d u ≠ 0 ∧ |size d u|<M}
  have get : ∀ N : ℕ, 0<N → ∃ u ∈ D, f u*(N:ℝ)^2≤1 := by
    intro N hn
    obtain ⟨r,s,t,hst,hs,ht,h⟩ := linear_form x (x^2) hn
    refine ⟨⟨r,s,t⟩,⟨norm_ne hd hst,?_⟩,h⟩
    change |norm d r s t|<M
    have hN : (1:ℝ)≤N := by exact_mod_cast hn
    have hb := norm_bound (r:=r) hN (by exact_mod_cast hs : |(s:ℝ)|≤N)
      (by exact_mod_cast ht : |(t:ℝ)|≤N) h
    rw [hx] at hb
    unfold norm at hb ⊢
    exact_mod_cast hb.trans_lt hM
  refine ⟨M,?_⟩
  change D.Infinite
  intro hD
  obtain ⟨v,hv,_⟩ := get 1 (by decide)
  obtain ⟨u,hu,hmin⟩ := hD.toFinset.exists_min_image f ⟨v,hD.mem_toFinset.mpr hv⟩
  have hn := (show u∈D from hD.mem_toFinset.mp hu).1
  have hfu : 0<f u := by
    apply abs_pos.mpr
    intro he
    apply hn
    have hzero := real_factor x (u.1:ℝ) u.2.1 u.2.2
    rw [he,zero_mul,hx] at hzero
    unfold size norm
    unfold norm at hzero
    exact_mod_cast hzero
  obtain ⟨N,hN⟩ := exists_nat_gt (1/f u)
  have hp : 0<N := by exact_mod_cast (lt_trans (by positivity) hN : (0:ℝ)<N)
  obtain ⟨w,hw,hle⟩ := get N hp
  have hmw := hmin w (hD.mem_toFinset.mpr hw)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hp
  have hlt : 1 < f w * (N:ℝ)^2 := calc
    1 < (N:ℝ)*f u := (div_lt_iff₀ hfu).mp hN
    _ = f u * N := by ring
    _ ≤ f w * (N:ℝ)^2 := mul_le_mul hmw (le_self_pow₀ h1 (by decide))
      (by positivity) (hfu.le.trans hmw)
  exact hlt.not_ge hle

open Set in
theorem infinite_fiber {d : ℤ} (hd : Noncube d) :
    ∃ k : ℤ, k≠0 ∧ {u | size d u=k}.Infinite := by
  obtain ⟨M,hM⟩ := bounded_values hd
  by_contra! h
  have hf := (finite_Ioo (-M) M).sdiff (t:={0})
  apply hM
  refine (hf.biUnion (t:=fun k => {u | size d u=k}) (fun k hk => h k hk.2)).subset ?_
  intro u hu
  exact mem_iUnion₂.mpr ⟨size d u,⟨abs_lt.mp hu.2,hu.1⟩,rfl⟩

#print axioms infinite_fiber
end ThreeCubesResearch.ReciprocalPlane

import Dec26GridCriterion

/-! The new scale is the sole varying coefficient in the lifted equations.
The norm and the zero coefficient still hold exactly. -/
namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra

def scaled (d z : ℤ) : Vec ℤ := ⟨-z,d,0⟩

theorem scaled_norm (n d z : ℤ) : N n (scaled d z) = n*d^3-z^3 := by
  simp only [N,scaled]
  ring

private theorem root_mod {n z d m : ℤ} (h : m ∣ n*d^3-z^3) (hc : IsCoprime d z) :
    ∃ w : ℤ, m ∣ n-w^3 ∧ m ∣ d*w-z := by
  have cp : IsCoprime d (n*d^3-z^3) := by
    rw [show n*d^3-z^3= -(z^3)+(n*d^2)*d by ring]
    exact (hc.pow_right.neg_right).add_mul_right_right _
  have cm := cp.of_isCoprime_of_dvd_right h
  have cm3 := cm.symm.pow_right (n:=3)
  obtain ⟨u,v,hv⟩ := cm
  have eqn : d*(u*z)-z = m*(-v*z) := by linear_combination z*hv
  refine ⟨u*z,?_,⟨_,eqn⟩⟩
  have hx : m ∣ d*(u*z)-z := ⟨_,eqn⟩
  have hz : m ∣ (d*(u*z))^3-z^3 :=
    ((Int.modEq_iff_dvd.mpr hx).pow 3).dvd
  apply cm3.dvd_of_dvd_mul_left
  convert dvd_sub h hz using 1
  ring

private theorem scaled_adj {n d z w m : ℤ} {P : Vec ℤ}
    (h : m ∣ n-w^3) (he : m ∣ d*w-z) (hp : m ∣ ev w P) :
    ∃ A, mul n (scaled d z) (adj n P) = sc m A := by
  obtain ⟨A,ha⟩ := divides_adjoint h hp
  obtain ⟨k,hk⟩ := he
  let Q := adj n P
  let U := mul n (thetaSub w) Q
  have hu : U = sc m A := ha
  refine ⟨⟨d*A.r+k*Q.r,d*A.s+k*Q.s,d*A.t+k*Q.t⟩,?_⟩
  have hj : mul n (scaled d z) Q =
      ⟨d*U.r+(d*w-z)*Q.r,d*U.s+(d*w-z)*Q.s,d*U.t+(d*w-z)*Q.t⟩ := by
    apply Vec.ext <;> simp only [U,mul,thetaSub,scaled] <;> ring
  change mul n (scaled d z) Q = _
  rw [hj,hu,hk]
  apply Vec.ext <;> simp only [sc] <;> ring

structure GridAt (n : ℤ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) (d : ℤ) : Prop where
  nonzero : q ≠ 0
  div_col : q ∣ N (n:Eis) B
  div_row : q.norm ∣ (mul n A (R n B)).r
  linear_coeff : (mul n A (R n B)).s = q.norm*d
  quadratic_coeff : (mul n A (R n B)).t = 0
  norm_eq : N n A = q.norm*((out n q B).re+(out n q B).im)

theorem at_one {n : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis} :
    GridAt n q A B 1 ↔ Grid n q A B := by
  constructor <;> rintro ⟨h,h1,h2,h3,h4,h5⟩ <;> exact ⟨h,h1,h2,by simpa using h3,h4,h5⟩

theorem GridAt.sound {n d : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}
    (h : GridAt n q A B d) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n*d^3 := by
  obtain ⟨C,hc⟩ := h.div_col
  obtain ⟨z,hz⟩ := h.div_row
  have row : mul n A (R n B) = sc q.norm (scaled d (-z)) := by
    apply Vec.ext <;> simp only [sc,scaled,neg_neg,mul_zero]
    · exact hz
    · exact h.linear_coeff
    · exact h.quadratic_coeff
  have eqn := congrArg (N n) row
  rw [norm_mul,norm_sc,scaled_norm,h.norm_eq,out_eq hc,norm_R,hc,map_mul] at eqn
  simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at eqn
  refine ⟨C.re,C.im,-z,?_⟩
  rw [pair_cube]
  apply mul_left_cancel₀ (pow_ne_zero 3 (EisensteinResidual.norm_pos h.nonzero).ne')
  linear_combination eqn

theorem scaled_lift {n d z : ℤ} (hn : ¬∃ a : ℤ, a^3=n)
    {C : Eis} (hc : C ≠ 0) (cop : IsCoprime d z)
    (he : C.re^3+C.im^3+z^3=n*d^3) :
    ∃ (q : Eis) (A : Vec ℤ) (B : Vec Eis),
      q.norm ≤ twistBound n ∧ GridAt n q A B d ∧ N (n:Eis) B = q*C ∧
      mul n A (R n B) = sc q.norm (scaled d z) := by
  have hn0 : n ≠ 0 := fun h => hn ⟨0,by simp [h]⟩
  have heq : n*d^3-z^3=C.norm*(C.re+C.im) := by rw [← he,pair_cube];ring
  obtain ⟨w,hw,hz⟩ := root_mod (show C.norm ∣ n*d^3-z^3 from ⟨_,heq⟩) cop
  obtain ⟨s,hs,hlo,hhi⟩ := scale_exists |n| (by have := abs_pos.mpr hn0; omega)
  obtain ⟨a,b,c,hb,hd,T,ht,hlt,h1,h2,h3⟩ := short_weighted s w hs C hc
  let B : Vec Eis := ⟨a,b,c⟩
  have hsmall : Small B s T := by
    refine ⟨max_le h1.1 h1.2,max_le h2.1 h2.2,?_⟩
    change s * max |c.re| |c.im| ≤ T
    rcases le_total |c.re| |c.im| with hl|hg
    · rw [max_eq_right hl]; exact h3.2
    · rw [max_eq_left hg]; exact h3.1
  obtain ⟨q,hq⟩ := N_dvd (B:=B) hw hd
  rw [_root_.mul_comm] at hq
  have hq0 : q ≠ 0 := by
    intro h
    exact nonvanishing (B:=B) hn hb (by rw [hq,h,zero_mul])
  obtain ⟨A,ha⟩ := scaled_adj hw hz (R_dvd (B:=B) hw hd)
  have hr : N n (R n B) = q.norm*C.norm := by rw [norm_R,hq,map_mul]
  have hm := (EisensteinResidual.norm_pos hc).ne'
  have row : mul n A (R n B) = sc q.norm (scaled d z) := by
    apply sc_inj hm
    rw [← mul_sc,← ha,adj_cancel,hr]
    apply Vec.ext <;> simp only [sc] <;> ring
  refine ⟨q,A,B,twist_bound hs hlo hhi hc ht hlt hsmall hq,
    ⟨hq0,⟨C,hq⟩,⟨-z,?_⟩,?_,?_,?_⟩,hq,row⟩
  · rw [row]; rfl
  · rw [row]; rfl
  · simp [row,sc,scaled]
  · have eqn := congrArg (N n) row
    rw [norm_mul,norm_sc,scaled_norm,hr,heq] at eqn
    rw [out_eq hq]
    simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id]
    apply mul_right_cancel₀ (mul_ne_zero (EisensteinResidual.norm_pos hq0).ne' hm)
    linear_combination eqn

#print axioms at_one
#print axioms GridAt.sound
#print axioms scaled_lift
end ThreeCubesResearch.NormGrid

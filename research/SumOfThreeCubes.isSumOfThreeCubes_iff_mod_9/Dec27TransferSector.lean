import Dec27TransferNarrow

/-! Squaring puts a new primitive factor into a prescribed narrow sector. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b c : ℤ} {V : Eis}

theorem double_bounds (hc : 1≤c) (hv : 0<V.im) (hb : 3*c*V.im<V.re)
    {j : ℕ} (hj : V.re≤(j+1:ℤ)*V.im) :
    0<(V^2).im ∧ c*(V^2).im≤(V^2).re ∧ (V^2).re≤(j:ℤ)*(V^2).im := by
  let x := V.re
  let y := V.im
  change 3*c*y<x at hb
  change x≤(j+1:ℤ)*y at hj
  have hx : 3*y<x := by nlinarith [mul_nonneg (by omega : 0≤c-1) hv.le]
  have hy : 0<y := hv
  have hx' : 0<x := by omega
  have ri : (V^2).im=(2*x-y)*y := by rw [sq,im_mul];unfold x y;ring
  have rr : (V^2).re=x^2-y^2 := by rw [sq,re_mul];unfold x y;ring
  rw [ri,rr]
  have h1 : 0<2*x-y := by omega
  refine ⟨mul_pos h1 hy,?_,?_⟩
  · have a : 0≤x-2*c*y := by nlinarith
    linarith [mul_nonneg a hx'.le,mul_nonneg (show 0≤c-1 by omega) (sq_nonneg y)]
  · have a := mul_le_mul_of_nonneg_right hj h1.le
    linarith [mul_nonneg (show 0≤x-3*y by omega) hx'.le,sq_nonneg y]

def Sector (c : ℤ) (V : Eis) := 0<V.im ∧ c*V.im≤V.re ∧ V.re≤3*c*V.im

theorem reach_sector (hc : 1≤c) (g : Good b P V.norm) (p : Primitive V) (e : Rel M V 1)
    (hi : 0<V.im) (h : c*V.im≤V.re) (j : ℕ) (hj : V.re≤(j:ℤ)*V.im) :
    ∃ U : Eis, Good b P U.norm ∧ Primitive U ∧ Rel M U 1 ∧ Sector c U := by
  induction j generalizing V with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hj
    exact (not_lt_of_ge hj ((mul_pos (by omega : 0<c) hi).trans_le h)).elim
  | succ j ih =>
    by_cases a : V.re≤3*c*V.im
    · exact ⟨V,g,p,e,hi,h,a⟩
    push_cast at hj
    obtain ⟨a1,a2,a3⟩ := double_bounds hc hi (lt_of_not_ge a) hj
    exact ih (V:=V^2) (by rw [map_pow];exact g.pow 2) (p.pow 2)
      (by simpa using e.pow 2) a1 a2 a3

theorem sector (r : Range b P M) (hc : 1≤c) (Q : ℕ) :
    ∃ V : Eis, Good b Q V.norm ∧ Primitive V ∧ Rel M V 1 ∧ Sector c V := by
  obtain ⟨R,N,le,dv,r'⟩ := enlarge r.ne Q M r.pos
  obtain ⟨V,hv,pv,ev,hi,h⟩ := narrow_primitive r' hc
  apply reach_sector hc (hv.weaken le) pv (ev.of_dvd (by exact_mod_cast dv)) hi h V.re.natAbs
  have he : V.re≤(V.re.natAbs:ℤ) := by omega
  nlinarith [mul_nonneg (by omega : 0≤V.im-1) (show 0≤(V.re.natAbs:ℤ) by omega)]

#print axioms sector

end ThreeCubesResearch.ResidualTransfer

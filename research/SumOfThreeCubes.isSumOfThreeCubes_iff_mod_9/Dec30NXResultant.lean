import Dec30NXCut

/-! A polynomial cutting the surface away from the origin permits only finitely many second coordinates. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Root.Runge

variable {n Q : ℝ} {f : ℝ → ℝ → ℝ}

noncomputable def elim (n Q : ℝ) (L T : ℝ[X]) :=
  pd n Q*L^2-pb n Q*L*T+pa n Q*T^2

theorem eval_elim (n Q : ℝ) (L T : ℝ[X]) (x : ℝ) :
    (elim n Q L T).eval x=
    d n Q x*(L.eval x)^2-b n Q x*L.eval x*T.eval x+a n Q x*(T.eval x)^2 := by
  simp [elim]

theorem nonzero (hn : n≠0) (hq : Q≠0) (L T : ℝ[X]) (hl : L.eval 0≠0) :
    elim n Q L T ≠ 0 := by
  intro e
  have h (x : ℝ) :
      d n Q x*(L.eval x)^2-b n Q x*L.eval x*T.eval x+a n Q x*(T.eval x)^2=0 := by
    rw [←eval_elim,e,eval_zero]
  obtain ⟨z,hz⟩ := negative hn Q
  have cont : Continuous (discr n Q) := by
    unfold discr a b d
    fun_prop
  have inf : Set.Infinite {x | discr n Q x<0} :=
    infinite_of_mem_nhds z ((isOpen_lt cont continuous_const).mem_nhds hz)
  have ht : T=0 := by
    apply T.eq_zero_of_infinite_isRoot
    refine inf.mono ?_
    intro x hx
    change discr n Q x<0 at hx
    change T.eval x=0
    by_contra ne
    have neg := mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero ne)
    have eq : discr n Q x*(T.eval x)^2 =
        (2*d n Q x*L.eval x-b n Q x*T.eval x)^2 := by
      unfold discr
      linear_combination -4*d n Q x*h x
    rw [eq] at neg
    exact not_lt_of_ge (sq_nonneg _) neg
  have z0 := h 0
  rw [ht,eval_zero] at z0
  simp [d,hn,hq,hl] at z0

theorem fiber_finite (hn : n≠0) (x Q : ℝ) :
    Set.Finite {w | F n Q x w=0} := by
  let p : ℝ[X] := C (a n Q x)+X*C (b n Q x)+X^2*C (d n Q x)
  have ev (w : ℝ) : p.eval w=F n Q x w := by unfold p F;simp;ring
  have nz : p≠0 := by
    intro z
    have h (w : ℝ) : F n Q x w=0 := by rw [←ev,z,eval_zero]
    have i := h 0
    have j := h 1
    have k := h (-1)
    unfold F at i j k
    rcases fiber hn x Q with e|e|e <;> apply e <;> linarith
  exact (finite_setOfPred_isRoot nz).subset (fun _ h => (ev _).trans h)

theorem Cut.finite (h : Cut n Q f) (hn : n≠0) (hq : Q≠0) (hf : f 0 0≠0) :
    Set.Finite {w | ∃ x, F n Q x w=0 ∧ f x w=0} := by
  obtain ⟨e,L,T,k⟩ := h
  have i := k 0 0 (zero n Q)
  rw [zero_mul,add_zero] at i
  have hl : L.eval 0≠0 := by
    rw [←i]
    exact mul_ne_zero (pow_ne_zero _ (by simp [d,hn,hq])) hf
  have ls := finite_setOfPred_isRoot (nonzero hn hq L T hl)
  refine (ls.biUnion (fun x _ => fiber_finite hn x Q)).subset ?_
  rintro w ⟨x,hx,hw⟩
  have g := k x w hx
  rw [hw,mul_zero] at g
  have hr : IsRoot (elim n Q L T) x := by
    rw [IsRoot,eval_elim,show L.eval x= -w*T.eval x by linarith only [g]]
    unfold F at hx
    linear_combination (T.eval x)^2*hx
  exact Set.mem_iUnion₂.mpr ⟨x,hr,hx⟩

#print axioms nonzero
#print axioms fiber_finite
#print axioms Cut.finite
end Root.Runge

end ThreeCubesResearch.NX

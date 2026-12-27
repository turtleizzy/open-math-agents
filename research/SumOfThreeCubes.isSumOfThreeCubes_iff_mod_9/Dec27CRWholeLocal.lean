import Dec27CRWholeIdentity
import Mathlib.Tactic.ComputeDegree

/-! The quadratic progression has no fixed prime divisor of its residual. -/
namespace ThreeCubesResearch.CRSplit.Whole
open Polynomial

variable {m b H K B c₀ D t z : ℤ} {p : ℕ}

theorem Chart.vary (c : Chart m b H K B c₀ D t z) (hp : p.Prime) (gt : 3<p)
    (a : ZMod p) : ∃ r : ZMod p, val (D:ZMod p) t z r ≠ a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := prime_two_three hp gt
  have h6 : (6:ZMod p)≠0 := by
    rw [show (6:ZMod p)=2*3 by ring]
    exact mul_ne_zero h2 h3
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have hn := h (-1)
  unfold val at h0 h1 hn
  have ed := (mul_eq_zero.mp (show 6*(D:ZMod p)=0 by
    linear_combination h1+hn-2*h0)).resolve_left h6
  have et := (mul_eq_zero.mp (show 6*(t:ZMod p)=0 by
    linear_combination h1-h0-3*ed)).resolve_left h6
  obtain ⟨u,v,e⟩ := c.cp
  have he := congrArg (fun x : ℤ => (x:ZMod p)) (show u*D+4*v*t=4 by
    linear_combination 4*e+u*c.de)
  push_cast at he
  apply pow_ne_zero 2 h2
  rw [ed,et] at he
  linear_combination -he

theorem Chart.avoid (c : Chart m b H K B c₀ D t z) (hp : p.Prime) (gt : 3<p)
    (f : (ZMod p)[X]) (nf : f≠0) (bd : 2*f.natDegree<p) :
    ∃ r : ZMod p, f.eval (val (D:ZMod p) t z r)≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  let g : (ZMod p)[X] := C (z:ZMod p)+C (6*(t:ZMod p))*X+C (3*(D:ZMod p))*X^2
  have eg (r : ZMod p) : g.eval r = val (D:ZMod p) t z r := by simp [g,val]
  have dg : g.natDegree≤2 := by unfold g;compute_degree!
  have gp : g.natDegree≠0 := by
    intro h
    obtain ⟨r,hr⟩ := c.vary hp gt (g.coeff 0)
    apply hr
    rw [←eg,eq_C_of_natDegree_eq_zero h,eval_C,coeff_C_zero]
  have ne : f.comp g ≠ 0 := by
    intro h
    have hd : f.natDegree * g.natDegree = 0 := by rw [←natDegree_comp,h,natDegree_zero]
    have d := (mul_eq_zero.mp hd).resolve_right gp
    rw [eq_C_of_natDegree_eq_zero d,C_comp] at h
    exact nf ((eq_C_of_natDegree_eq_zero d).trans h)
  obtain ⟨r,hr⟩ := (f.comp g).exists_eval_ne_zero_of_natDegree_lt_card ne (by
    rw [Cardinal.mk_fintype,ZMod.card,natDegree_comp,mul_comm]
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right _ dg) bd)
  exact ⟨r,by rwa [eval_comp,eg] at hr⟩

theorem Chart.large (c : Chart m b H K B c₀ D t z) (hp : p.Prime) (gt : 6<p) :
    ∃ r : ZMod p, (m:ZMod p)^2*val (D:ZMod p) t z r ^3-(b:ZMod p)≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := C ((m:ZMod p)^2)*X^3-C (b:ZMod p)
  have nf : f≠0 := by
    intro h
    have h0 := congrArg (fun g : (ZMod p)[X] => g.eval 0) h
    have h1 := congrArg (fun g : (ZMod p)[X] => g.eval 1) h
    simp [f] at h0
    have hm := c.s.f.unit hp (x:=0) (by simp [h0])
    simp [f,h0,hm] at h1
  have bd : f.natDegree ≤ 3 := by unfold f;compute_degree!
  obtain ⟨r,hr⟩ := c.avoid hp (by omega) f nf (by omega)
  exact ⟨r,by simpa [f] using hr⟩

theorem Chart.small (c : Chart m b H K B c₀ D t z) (hp : p.Prime) (hi : p%3=2) (gt : 3<p) :
    ∃ r : ZMod p, (m:ZMod p)^2*val (D:ZMod p) t z r ^3-(b:ZMod p)≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := c.vary hp gt z
  by_contra! h
  have h0 : (m:ZMod p)^2*(z:ZMod p)^3-b=0 := by simpa [val] using h 0
  have hm := c.s.f.unit hp h0
  apply hr
  apply (InertPrimeCancellation.cube_bijective hi).injective
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  linear_combination h r-h0

theorem Chart.local_choice (c : Chart m b H K B c₀ D t z) (hp : p.Prime) :
    ∃ r : ℤ, ¬ (p:ℤ)∣m^2*val D t z r ^3-b := by
  have := hp.two_le
  by_cases h : p≤3
  · refine ⟨0,?_⟩
    interval_cases p
    · have e := (c.move 0).parity
      omega
    · have e := (c.move 0).mod_residual
      unfold Int.ModEq at e
      omega
  have e : ∃ r : ZMod p, (m:ZMod p)^2*val (D:ZMod p) t z r ^3-(b:ZMod p)≠0 := by
    by_cases hl : 6<p
    · exact c.large hp hl
    have h5 : p=5 := by interval_cases p <;> norm_num at *
    exact c.small hp (by omega) (by omega)
  obtain ⟨r,hr⟩ := e
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨r.val,?_⟩
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [val] using hr

#print axioms Chart.local_choice
#print axioms Chart.avoid

end ThreeCubesResearch.CRSplit.Whole

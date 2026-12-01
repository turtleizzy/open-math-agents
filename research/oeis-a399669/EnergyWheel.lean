import EnergyPrime

/-! The reduced three-variable wheel for four prime linear forms has arbitrarily small density. -/

namespace A399669.Energy
open Filter Topology Finset

noncomputable def cellDensity (d : ℕ) : ℝ := (cellCount d : ℝ)/(d.totient:ℝ)^3

theorem cellDensity_prime {p : ℕ} (hp : p.Prime) :
    cellDensity p = 1-((p:ℝ)-2)/((p:ℝ)-1)^2 := by
  have hp2 := hp.two_le
  have hb : (p-1)*(p-2) ≤ (p-1)^3 := by
    calc
      _ ≤ (p-1)*(p-1)^2 := Nat.mul_le_mul_left _ ((show p-2≤p-1 by omega).trans (Nat.le_pow (by decide : 0<2)))
      _ = _ := by ring
  rw [cellDensity,cellCount_prime hp,Nat.totient_prime hp,Nat.cast_sub hb]
  push_cast [Nat.cast_sub (show 1≤p by omega),Nat.cast_sub hp2]
  have hne : (p:ℝ)-1≠0 := by exact_mod_cast (show (p:ℤ)-1≠0 by omega)
  field_simp

theorem cellDensity_mul {m n : ℕ} (hc : m.Coprime n) :
    cellDensity (m*n)=cellDensity m*cellDensity n := by
  simp only [cellDensity,cellCount_mul hc,Nat.totient_mul hc,Nat.cast_mul,mul_pow]
  ring

theorem cellDensity_one : cellDensity 1=1 := by
  have hu : IsUnit (form ((0,0,0) : Triple (ZMod 1))) :=
    (Subsingleton.elim (form ((0,0,0) : Triple (ZMod 1))) 1) ▸ isUnit_one
  let : Nonempty {t : Triple (ZMod 1) // IsUnit (form t)} := ⟨⟨(0,0,0),hu⟩⟩
  have h : cellCount 1=1 := Nat.card_unique
  rw [cellDensity,h]
  norm_num

theorem wheel_product (P : Finset ℕ) (hP : ∀ p∈P, p.Prime) :
    Squarefree (∏ p∈P,p) ∧
      cellDensity (∏ p∈P,p) = ∏ p∈P,cellDensity p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [cellDensity_one]
  | insert p P hnot ih =>
    have hp := hP p (mem_insert_self ..)
    have hP' (q) (hq : q∈P) := hP q (mem_insert_of_mem hq)
    obtain ⟨hs,hd⟩ := ih hP'
    have hcop : p.Coprime (∏ q∈P,q) := Nat.coprime_prod_right_iff.2 (fun q hq =>
      (Nat.coprime_primes hp (hP' q hq)).2 (fun hh => hnot (hh ▸ hq)))
    simp only [prod_insert hnot,Nat.squarefree_mul hcop,cellDensity_mul hcop]
    exact ⟨⟨hp.squarefree,hs⟩,congrArg (cellDensity p * ·) hd⟩

/-- The proportion of reduced triples which keep the fourth linear form coprime
to a suitable squarefree wheel is arbitrarily small. Its prime divisors may
all be chosen larger than any prescribed starting bound. -/
theorem exists_small_cell_density (start : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ P : Finset ℕ, (∀ p∈P, p.Prime ∧ start<p) ∧
      0 < (∏ p∈P,p) ∧ Squarefree (∏ p∈P,p) ∧ cellDensity (∏ p∈P,p) < ε := by
  classical
  let f (n : ℕ) := if n.Prime then 1/(n:ℝ) else 0
  have hnosum : ¬Summable f := by
    have he : f = Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) := by
      funext n
      by_cases hp : n.Prime <;> simp [f,hp]
    rw [he]
    exact not_summable_one_div_on_primes
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by
    dsimp [f]; split <;> positivity)).1 hnosum
  let M := max 3 (start+1)
  obtain ⟨N,hN,hbig⟩ := ((eventually_ge_atTop M).and
    (hdiv.eventually_gt_atTop (-2*Real.log ε+∑ p∈range M, f p))).exists
  let P := (Ico M N).filter Nat.Prime
  have hp (p) (h : p∈P) := (mem_filter.1 h).2
  have hl (p) (h : p∈P) := (mem_Ico.1 (mem_filter.1 h).1).1
  obtain ⟨hsf,hprod⟩ := wheel_product P hp
  refine ⟨P,fun p h => ⟨hp p h, by have := hl p h; dsimp [M] at this; omega⟩,
    prod_pos (fun p h => (hp p h).pos),hsf,?_⟩
  have hmass : -2*Real.log ε < ∑ p∈P,1/(p:ℝ) := by
    have he : (∑ p∈P,1/(p:ℝ)) = ∑ p∈Ico M N,f p := by rw [sum_filter]
    rw [he]
    linarith [sum_range_add_sum_Ico f hN]
  calc
    _ = ∏ p∈P,cellDensity p := hprod
    _ ≤ ∏ p∈P, Real.exp (-(1/(p:ℝ))/2) := by
      apply Finset.prod_le_prod
      · intro p _
        unfold cellDensity
        positivity
      · intro p h
        have h3 : (3:ℝ) ≤ p := by exact_mod_cast (le_max_left _ _).trans (hl p h)
        have hloc : 1/(p:ℝ)/2 ≤ ((p:ℝ)-2)/((p:ℝ)-1)^2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos (by linarith))]
          nlinarith [mul_nonneg (show 0≤(p:ℝ)-3 by linarith) (show 0≤(p:ℝ) by positivity)]
        rw [cellDensity_prime (hp p h)]
        exact (sub_le_sub_left hloc 1).trans (by simpa only [neg_div] using Real.one_sub_le_exp_neg (1/(p:ℝ)/2))
    _ = Real.exp (-(∑ p∈P,1/(p:ℝ))/2) := by
      rw [←Real.exp_sum]
      simp [←sum_div,←sum_neg_distrib]
    _ < ε := by
      rw [← Real.exp_log hε]
      exact Real.exp_lt_exp.2 (by linarith)

end A399669.Energy
#print axioms A399669.Energy.cellDensity_prime
#print axioms A399669.Energy.exists_small_cell_density

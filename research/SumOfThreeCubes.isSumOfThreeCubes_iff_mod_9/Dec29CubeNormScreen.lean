import Dec29CubeNormSwap

/-! Both divisor searches have explicit bounds at noncube levels. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

def Noncube (n : ℤ) := ∀ x : ℤ, n≠x^3

variable {n u v w k : ℤ} {e : Eis}

theorem carrier_pos (t : Noncube n) (u v : ℤ) : 0<(carrier n u v).norm := by
  apply EisensteinResidual.norm_pos
  intro b
  have p := congrArg QuadraticAlgebra.re b
  have q := congrArg QuadraticAlgebra.im b
  simp [carrier,arg,pow_succ] at p q
  have a : 3*v*u*(v-u)=0 := by linear_combination -q
  rcases mul_eq_zero.mp a with h|h
  · rcases mul_eq_zero.mp h with j|j
    · have v0 := (mul_eq_zero.mp j).resolve_left (by decide)
      subst v
      exact t u (by linear_combination p)
    · subst u
      exact t v (by linear_combination p)
  have e := sub_eq_zero.mp h
  subst v
  exact t (-u) (by linear_combination p)

theorem edge_pos (t : Noncube n) (nz : k≠0) (b : base u v w k=n) :
    0<(edge u v w k).norm := by
  by_contra! bad
  have j := identity u v w k
  rw [b,le_antisymm bad (EisensteinResidual.norm_nonneg _),add_zero] at j
  have d : k∣pole u v w k := by
    apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
    rw [←j]
    exact dvd_mul_left ..
  obtain ⟨x,hx⟩ := d
  apply t x
  rw [hx] at j
  apply mul_left_cancel₀ (pow_ne_zero 3 nz)
  linear_combination j

theorem passes (nz : k≠0) (b : base u v w k=n) (s : Split k (edge u v w k) e) :
    9*k∣(carrier n u v).norm ∧ k^2*e.norm∣(edge u v w k).norm := by
  obtain ⟨x,y,z,h,_,_⟩ := s.read nz ((congrArg (·*k^3) b.symm).trans (identity u v w k))
  have r : (face u v w).norm=k*(u+v-z) := by
    unfold pole at h
    linear_combination -h
  refine ⟨⟨other u v w k (u+v-z), b ▸ divisor u v w k _ r⟩,?_⟩
  obtain ⟨X,hX⟩ := s.divides
  rw [hX,map_mul,map_mul,QuadraticAlgebra.norm_star,show (k:Eis).norm=k^2 by simp]
  exact dvd_mul_right ..

theorem box (t : Noncube n) (nz : k≠0) (b : base u v w k=n)
    (s : Split k (edge u v w k) e) :
    |9*k|≤(carrier n u v).norm ∧ k^2*e.norm≤(edge u v w k).norm := by
  have h := passes nz b s
  have d : |9*k|∣(carrier n u v).norm := by
    rcases le_total 0 (9*k) with j|j
    · rw [abs_of_nonneg j]; exact h.1
    rw [abs_of_nonpos j,neg_dvd]
    exact h.1
  exact ⟨Int.le_of_dvd (carrier_pos t u v) d,
    Int.le_of_dvd (edge_pos t nz b) h.2⟩

#print axioms carrier_pos
#print axioms edge_pos
#print axioms passes
#print axioms box

end ThreeCubesResearch.CubeNorm

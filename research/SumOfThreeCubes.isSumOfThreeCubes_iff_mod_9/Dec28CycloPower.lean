import Dec28CycloProduct

/-! On every large successful row at least one factor has unbounded cofactor after removing any single prime power. -/
namespace ThreeCubesResearch.CycloGap

def Near (e : ℕ) (m : ℤ) : Prop :=
  ∃ u v : ℤ, ∃ k : ℕ, Prime u ∧ v≠0 ∧ v.natAbs≤e ∧ m=v*u^k

variable {P D A G n l N p r W x δ m v q Y Z : ℤ}

theorem Choice.mult (h : Choice m q Y Z) {f : ℤ} (dv : v∣f) :
    Choice (v*m) (f*q) Y Z := by
  obtain ⟨a,ha⟩ := dv
  subst f
  have u (t : ℤ) (h : m∣q*t) : v*m∣v*a*q*t := by
    rw [show v*a*q*t=a*(v*(q*t)) by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left v h) _
  exact h.imp (u _) (u _)

theorem Point.near_sign (s : Seed P D A G n l) (h : Point P D A n l N p r W x δ)
    {e : ℕ} (d : m∣E P D p W) (a : Near e m) :
    Choice m (e.factorial*(6*G*P^7)) (P*δ) (G*p) := by
  obtain ⟨u,v,k,hp,hv,y,rfl⟩ := a
  have g : v∣(e.factorial:ℤ) := Int.natAbs_dvd_natAbs.mp
    (by simpa using Nat.dvd_factorial (Int.natAbs_pos.mpr hv) y)
  exact (h.sign s hp ((dvd_mul_left _ v).trans d)).mult g

theorem power_bound (s : Seed P D A G n l) (N b : ℤ) (e : ℕ) :
    ∃ H : ℤ, ∀ p r W x δ : ℤ, Point P D A n l N p r W x δ → r^2≤b*|p| →
      Near e (L P D p) → Near e W → r≤H := by
  have hq : (e.factorial:ℤ)*(6*G*P^7)≠0 := mul_ne_zero
    (by exact_mod_cast Nat.factorial_ne_zero e)
    (mul_ne_zero (mul_ne_zero (by decide) s.G0) (pow_ne_zero 7 s.P0))
  obtain ⟨H,u⟩ := both s hq N b
  refine ⟨H,?_⟩
  intro p r W x δ h y a g
  exact u p r W x δ h y (h.near_sign s (dvd_mul_right _ W) a)
    (h.near_sign s (dvd_mul_left _ _) g)

#print axioms power_bound

end ThreeCubesResearch.CycloGap

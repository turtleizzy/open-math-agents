import Dec28SampleRank

/-! A single constant works at every integer argument and for all fractional multipliers. -/
namespace ThreeCubesResearch.SampleHeight

open NormGrid CubicBalance EisensteinResidual QuadraticAlgebra Matrix

def samples (i : I) : ℤ := ((finProdFinEquiv (m:=3) (n:=3) i).val:ℤ)

theorem samples_inj : Function.Injective samples := by
  intro i j h
  apply (finProdFinEquiv (m:=3) (n:=3)).injective
  apply Fin.ext
  unfold samples at h
  exact_mod_cast h

theorem bound (r : W) (F : Forms) : ∃ L : ℤ, Bound r F L := by
  obtain ⟨A,a⟩ := (Set.finite_range (fun i => |r i|)).bddAbove
  obtain ⟨B,b⟩ := (Set.finite_range (fun p : I × Fin 3 => |F p.1 p.2|)).bddAbove
  obtain ⟨C,c⟩ := (Set.finite_range
    (fun p : I × I => |(sample r F).adjugate p.1 p.2|)).bddAbove
  refine ⟨max 1 (max A (max B C)),by omega,?_,?_,?_⟩
  · intro i
    exact (a ⟨i,rfl⟩).trans (by omega)
  · intro i j
    exact (b ⟨(i,j),rfl⟩).trans (by omega)
  intro i j
  exact (c ⟨(i,j),rfl⟩).trans (by omega)

def cost (D : ℤ) (β γ : Eis) := β.norm^4+4*D^6*γ.norm^3*β.norm

theorem cost_one (D : ℤ) (β γ : Eis) (nz : β.norm≠0) : 1≤cost D β γ := by
  have b : 1≤β.norm := by have := EisensteinResidual.norm_nonneg β;omega
  have g := EisensteinResidual.norm_nonneg γ
  exact (one_le_pow₀ b (n:=4)).trans (le_add_of_nonneg_right (by positivity))

variable {n k C D : ℤ} {U : Vec ℤ} {P : ℕ}

theorem uniform (s : Seed n P k C D U) (ne : n≠0) :
    ∃ L : ℤ, 0<L ∧ ∀ {t Y : ℤ} {β γ X : Eis}, Return n C D t Y U β γ X →
      t^6≤L*cost D β γ := by
  obtain ⟨N,B⟩ := bound samples (values samples (system n C D U))
  have pn := B.pos
  refine ⟨(2*N)^6+(54*N^4)^2,by positivity,?_⟩
  intro t Y β γ X p
  have c := cost_one D β γ p.den
  have g : 0≤cost D β γ := by omega
  by_cases big : 2*N≤|t|
  · exact (p.lower B (rank s ne samples_inj) big).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) g)
  have l := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge big) 6
  rw [Even.pow_abs (by decide : Even 6)] at l
  exact l.trans ((le_add_of_nonneg_right (sq_nonneg (54*N^4))).trans
    (le_mul_of_one_le_right (by positivity) c))

#print axioms uniform

end ThreeCubesResearch.SampleHeight

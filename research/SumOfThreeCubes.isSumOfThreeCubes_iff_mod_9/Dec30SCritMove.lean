import Dec29FXMeshBasis

/-! Integer versions of the gap estimates under a change of modulus.
The ratio of successive minima is insensitive to real normalization.
We use the maximum norm throughout. -/

namespace ThreeCubesResearch.SCrit

open Stride FX.Mesh

variable {L M : Vec → Prop} {u v x : Vec} {g D A B : ℤ}

/-- A shortest nonzero vector. -/
structure First (L : Vec → Prop) (u : Vec) : Prop where
  mem : L u
  ne : u ≠ 0
  shortest : ∀ x, L x → x ≠ 0 → sz u ≤ sz x

/-- The first two successive minima have ratio at least g. -/
structure Gap (L : Vec → Prop) (u : Vec) (g : ℤ) : Prop extends First L u where
  apart : ∀ x, L x → cross u x ≠ 0 → g * sz u ≤ sz x

/-- We only need this elementary closure property of integral lattices. -/
def Stable (L : Vec → Prop) : Prop := ∀ x y, L x → L y → ∀ a : ℤ, L (x+a • y)

theorem cross_off (a b c : ℤ) (x u v w : Vec) (h : a • x = b • u + c • w)
    (f : a • v = u) (z : cross v x ≠ 0) (pa : 0 < a) :
    cross u w ≠ 0 := by
  intro t
  have e : (a^2) • cross v x = c • cross u w := by
    calc
      _ = cross (a • v) (a • x) := by ext i; fin_cases i <;> simp [cross] <;> ring
      _ = _ := by rw [f,h]; ext i; fin_cases i <;> simp [cross] <;> ring
  rw [t,smul_zero] at e
  exact z ((smul_eq_zero.mp e).resolve_left (by positivity))

theorem adjust (pd : 0 < D) (st : Stable L) (fu : L u) (fw : L x) (a : ℤ) :
    ∃ b : ℤ, |b| < D ∧ ∃ w, L w ∧ a • u + D • x = b • u + D • w := by
  refine ⟨a % D, ?_, x + (a / D) • u, st _ _ fw fu _, ?_⟩
  · rw [abs_of_nonneg (Int.emod_nonneg _ pd.ne')]
    exact Int.emod_lt_of_pos _ pd
  · rw [smul_add,smul_smul]
    nth_rw 1 [← Int.emod_add_mul_ediv a D]
    rw [add_smul]
    abel

/-- A strong step. In unnormalized coordinates A=1 for inserting primes
on the gradient side, and A=D for deleting primes on the tangent side. -/
theorem Gap.strong (f : Gap L u g) (st : Stable L) (pd : 0 < D) (pa : 0 < A)
    (m : M v) (e : A • v = u)
    (step : ∀ y, M y → ∃ a : ℤ, ∃ w, L w ∧ A • y = a • u + D • w)
    (sub : ∀ y, M y → L (A • y)) :
    Gap M v (D * (g-1)) := by
  have sv : A * sz v = sz u := by
    rw [← e, sc_sz, abs_of_pos pa]
  refine ⟨⟨m,fun z => f.ne (by rw [← e,z,smul_zero]),?_⟩,?_⟩
  · intro x hx nz
    apply le_of_mul_le_mul_left _ pa
    rw [sv,← abs_of_pos pa,← sc_sz]
    exact f.shortest _ (sub x hx) (smul_ne_zero pa.ne' nz)
  · intro x hx z
    obtain ⟨a,w,hw,eq⟩ := step x hx
    obtain ⟨b,hb,w',hw',eq'⟩ := adjust pd st f.mem hw a
    have k := eq.trans eq'
    have d := f.apart w' hw' (cross_off _ _ _ x u v w' k e z pa)
    have t : A • x - b • u = D • w' := by rw [k]; abel
    have y := sub_sz (A • x) (b • u)
    rw [t,sc_sz,sc_sz,sc_sz,abs_of_pos pd,abs_of_pos pa] at y
    have a1 := mul_le_mul_of_nonneg_left d pd.le
    have a2 := mul_le_mul_of_nonneg_right hb.le (sz_nonneg u)
    apply le_of_mul_le_mul_left _ pa
    rw [mul_left_comm,sv]
    linarith

/-- A reverse step retains the unique shortest line below the old gap. -/
theorem Gap.retain (f : Gap L u g) (pa : 0 < A) (pb : 0 < B)
    (small : A*B < g) (m : M (A • u)) (sub : ∀ y, M y → L (B • y))
    (w : First M v) : cross u v = 0 := by
  by_contra n
  have z : cross u (B • v) ≠ 0 := by
    rw [show cross u (B • v) = B • cross u v by
      ext i; fin_cases i <;> simp [cross] <;> ring]
    exact smul_ne_zero pb.ne' n
  have d := f.apart _ (sub v w.mem) z
  have l := w.shortest _ m (smul_ne_zero pa.ne' f.ne)
  rw [sc_sz,abs_of_pos pa] at l
  rw [sc_sz,abs_of_pos pb] at d
  have k := mul_le_mul_of_nonneg_left l pb.le
  have t := mul_lt_mul_of_pos_right small (sz_pos f.ne)
  linarith

#print axioms cross_off
#print axioms adjust
#print axioms Gap.strong
#print axioms Gap.retain

end ThreeCubesResearch.SCrit

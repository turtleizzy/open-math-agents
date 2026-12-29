import Dec29ICNOrder

/-! An integral model of the ideal of the orbit lattice. -/
namespace ThreeCubesResearch.ICN.Tensor
open Matrix

variable {R : Type*} [CommRing R]

def companion (A : Mat R) : Mat R :=
  !![0,0,A.det; 1,0,-A.adjugate.trace; 0,1,A.trace]

theorem cayley (A : Mat R) :
    A * (A * A) = A.det • 1 + (-A.adjugate.trace) • A + A.trace • (A * A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.trace, det_fin_three,
      adjugate_fin_three] <;> ring

theorem companion_apply (A : Mat R) (g : V R) :
    companion A *ᵥ g =
    ![A.det * g 2, g 0 - A.adjugate.trace * g 2, g 1 + A.trace * g 2] := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [companion]
  ring

theorem action_companion (A : Mat R) (g : V R) :
    action A (companion A *ᵥ g) = A * action A g := by
  rw [companion_apply]
  simp only [action, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, cayley]
  simp
  module

theorem action_prod (A : Mat R) (u g : V R) :
    action A (action (companion A) g *ᵥ u) = action A g * action A u := by
  have h (a b : R) (x y : V R) :
      action A (a • x + b • y) = a • action A x + b • action A y := by
    simp only [action, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    module
  have h₂ (a : R) (x y : V R) :
      action A (x + a • y) = action A x + a • action A y := by
    simpa using h 1 a x y
  rw [action.eq_def (companion A) g, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
    smul_mulVec, one_mulVec, ← mulVec_mulVec, h₂, h, action_companion,
    action_companion, action_companion, action.eq_def A g, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]

theorem companion_col (A : Mat R) (v g : V R) :
    cols A v *ᵥ companion A *ᵥ g = A *ᵥ cols A v *ᵥ g := by
  rw [cols_action, cols_action, action_companion, mulVec_mulVec]

theorem norm_companion [IsDomain R] (A : Mat R) (v : V R) (h : J A v ≠ 0)
    (g : V R) : (action (companion A) g).det = (action A g).det := by
  have hi : cols A v * action (companion A) g = action A g * cols A v := by
    apply Matrix.ext_iff_mulVec.mpr
    intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec, cols_action, cols_action, action_prod,
      mulVec_mulVec]
  have hd := congrArg Matrix.det hi
  rw [det_mul, det_mul, det_cols, mul_comm _ (J A v)] at hd
  exact mul_left_cancel₀ h hd

theorem cols_inj [IsDomain R] (A : Mat R) (v : V R) (h : J A v ≠ 0)
    {x y : V R} (e : cols A v *ᵥ x = cols A v *ᵥ y) : x = y := by
  have h₁ := congrArg (fun a => (cols A v).adjugate *ᵥ a) e
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, det_cols] at h₁
  ext i
  exact mul_left_cancel₀ h (congrFun h₁ i)

def coord (A : Mat R) (v w : V R) : V R := (cols A v).adjugate *ᵥ w

def lattice (A : Mat ℤ) (v : V ℤ) : Set (V ℤ) :=
  {u | ∀ i, J A v ∣ (cols A v *ᵥ u) i}

theorem col_coord (A : Mat R) (v w : V R) :
    cols A v *ᵥ coord A v w = J A v • w := by
  rw [coord, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, det_cols]

theorem lattice_iff (A : Mat ℤ) (v : V ℤ) (h : J A v ≠ 0) (u : V ℤ) :
    u ∈ lattice A v ↔ ∃ w, u = coord A v w := by
  change (∀ i, J A v ∣ (cols A v *ᵥ u) i) ↔ _
  constructor
  · intro hd
    choose w hw using hd
    exact ⟨w, cols_inj A v h (by rw [col_coord]; exact funext hw)⟩
  · rintro ⟨w,rfl⟩ i
    rw [col_coord]
    exact dvd_mul_right _ _

theorem coord_inj [IsDomain R] (A : Mat R) (v : V R) (h : J A v ≠ 0)
    {x y : V R} (e : coord A v x = coord A v y) : x = y := by
  have h₁ := congrArg (fun a => cols A v *ᵥ a) e
  simp only [col_coord] at h₁
  ext i
  exact mul_left_cancel₀ h (congrFun h₁ i)

theorem coord_mul [IsDomain R] (A : Mat R) (v : V R) (h : J A v ≠ 0)
    (g w : V R) :
    action (companion A) g *ᵥ coord A v w = coord A v (action A g *ᵥ w) := by
  apply cols_inj A v h
  rw [cols_action, action_prod, ← mulVec_mulVec, ← cols_action A v (coord A v w),
    col_coord, col_coord, mulVec_smul]

theorem lattice_mul (A : Mat ℤ) (v : V ℤ) (h : J A v ≠ 0) (g u : V ℤ)
    (hu : u ∈ lattice A v) : action (companion A) g *ᵥ u ∈ lattice A v := by
  rw [lattice_iff A v h] at hu ⊢
  obtain ⟨w,rfl⟩ := hu
  exact ⟨action A g *ᵥ w, coord_mul A v h g w⟩

theorem orbit_surj (A : Mat ℤ) (w : V ℤ) :
    (∀ x : V ℤ, ∃ g : V ℤ, action A g *ᵥ w = x) ↔ IsUnit (J A w) := by
  simp_rw [← cols_action]
  change Function.Surjective (cols A w).mulVec ↔ _
  rw [mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, det_cols]

def principal (A : Mat ℤ) (v : V ℤ) : Prop :=
  ∃ u ∈ lattice A v, ∀ z ∈ lattice A v, ∃ g, action (companion A) g *ᵥ u = z

theorem principal_iff (A : Mat ℤ) (v : V ℤ) (h : J A v ≠ 0) :
    principal A v ↔ ∃ w : V ℤ, IsUnit (J A w) := by
  constructor
  · rintro ⟨u,hu,gen⟩
    obtain ⟨w,rfl⟩ := (lattice_iff A v h u).mp hu
    refine ⟨w,(orbit_surj A w).mp ?_⟩
    intro x
    obtain ⟨g,hg⟩ := gen (coord A v x) ((lattice_iff A v h _).mpr ⟨x,rfl⟩)
    rw [coord_mul A v h] at hg
    exact ⟨g, coord_inj A v h hg⟩
  · rintro ⟨w,hw⟩
    refine ⟨coord A v w,(lattice_iff A v h _).mpr ⟨w,rfl⟩,?_⟩
    intro z hz
    obtain ⟨x,rfl⟩ := (lattice_iff A v h z).mp hz
    obtain ⟨g,rfl⟩ := (orbit_surj A w).mpr hw x
    exact ⟨g,coord_mul A v h g w⟩

theorem principal_G (p q v : V ℤ) (hp : IsUnit (f p)) (h : G p q v ≠ 0) :
    principal (T p q) v ↔ ∃ w : V ℤ, IsUnit (G p q w) := by
  have hj : J (T p q) v ≠ 0 := by rw [← G_index]; exact mul_ne_zero hp.ne_zero h
  simp_rw [principal_iff _ _ hj, ← G_index, IsUnit.mul_iff, hp, true_and]

#print axioms cayley
#print axioms action_companion
#print axioms action_prod
#print axioms norm_companion
#print axioms lattice_iff
#print axioms coord_mul
#print axioms lattice_mul
#print axioms orbit_surj
#print axioms principal_iff
#print axioms principal_G
end ThreeCubesResearch.ICN.Tensor

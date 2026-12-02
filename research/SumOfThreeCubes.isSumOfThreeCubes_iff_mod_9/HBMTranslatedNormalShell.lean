import HBMTranslatedNormalPlane

/-! Primitive cross-product normalization and the number of possible normal
vectors on each shell of a signed three-coordinate integer cube. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedNormalShell
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedTraceCross HBMTranslatedNormalPlane
open scoped Matrix Classical

def normal (v : Vec) : Vec := fun i => v i/(content v:ℤ)

theorem normalize (v : Vec) : (content v:ℤ) • normal v=v := by
  funext i
  change (content v:ℤ)*(v i/(content v:ℤ))=v i
  rw [mul_comm];exact Int.ediv_mul_cancel ((dvd_iff ..).1 (dvd_refl _) i)

theorem primitive {v : Vec} (nz : v≠0) : content (normal v)=1 := by
  have p := (content_bounds nz (entry_le_mag v)).1
  have e := congrArg content (normalize v)
  rw [content_smul,Int.natAbs_natCast] at e
  exact Nat.eq_of_mul_eq_mul_left p (by simpa using e : content v*content (normal v)=content v*1)

theorem mag_normal {v : Vec} (nz : v≠0) : 0< mag (normal v) := by
  by_contra! bad
  have nzero : normal v=0 := funext (fun i => by have h := entry_le_mag (normal v) i;change normal v i=0;omega)
  exact nz (by rw [←normalize v,nzero,smul_zero])

theorem orthogonal (x y : Vec) (nz : x ⨯₃ y≠0) :
    normal (x ⨯₃ y) ⬝ᵥ x=0 ∧ normal (x ⨯₃ y) ⬝ᵥ y=0 := by
  let v := x ⨯₃ y
  have e := normalize v
  have cp : (content v:ℤ)≠0 := by exact_mod_cast (content_bounds nz (entry_le_mag v)).1.ne'
  have ox : v ⬝ᵥ x=0 := by dsimp [v];rw [dotProduct_comm];exact dot_self_cross x y
  have oy : v ⬝ᵥ y=0 := by dsimp [v];rw [dotProduct_comm];exact dot_cross_self x y
  rw [←e,smul_dotProduct,smul_eq_mul,mul_eq_zero] at ox oy
  exact ⟨ox.resolve_left cp,oy.resolve_left cp⟩

def cube (T : ℕ) : Finset Vec := Fintype.piFinset (fun _ : Fin 3 => Icc (-(T:ℤ)) (T:ℤ))

theorem mem_cube {v : Vec} {T : ℕ} : v∈cube T ↔ mag v≤T := by
  rw [cube,Fintype.mem_piFinset]
  constructor
  · intro h;apply mag_le;intro i
    have hi := abs_le.2 (mem_Icc.1 (h i))
    exact_mod_cast ((Int.natCast_natAbs _).le.trans hi)
  · intro h i;apply mem_Icc.2;apply abs_le.1
    rw [←Int.natCast_natAbs];exact_mod_cast (entry_le_mag v i).trans h

theorem cube_size (T : ℕ) : (cube T).card=(2*T+1)^3 := by
  have e : (Icc (-(T:ℤ)) (T:ℤ)).card=2*T+1 := by rw [Int.card_Icc];omega
  simp [cube,e]

def shell (t : ℕ) := cube (t+1) \ cube t

theorem mem_shell {v : Vec} {t : ℕ} : v∈shell t ↔ mag v=t+1 := by rw [shell,mem_sdiff,mem_cube,mem_cube];omega

theorem shell_size (t : ℕ) : (shell t).card≤26*(t+1)^2 := by
  have sub : cube t⊆cube (t+1) := fun v hv => mem_cube.2 ((mem_cube.1 hv).trans (Nat.le_succ _))
  rw [shell,card_sdiff_of_subset sub,cube_size,cube_size]
  apply Nat.sub_le_of_le_add;ring_nf;omega

theorem magnitude {D W : ℕ} {x y : Vec} (wx : mag x≤W) (wy : mag y≤W)
    (div : D≤content (x ⨯₃ y)) : D*mag (normal (x ⨯₃ y))≤2*W^2 := by
  let v := x ⨯₃ y
  obtain ⟨i,hi⟩ := attain (normal v)
  have z := congrArg Int.natAbs (congrFun (normalize v) i)
  change ((content v:ℤ)*normal v i).natAbs=(v i).natAbs at z
  rw [Int.natAbs_mul,Int.natAbs_natCast,hi] at z
  have h (a : Vec) : HBMTranslatedPlaneLattice.ht (project i a)≤ mag a := max_le (entry_le_mag a _) (entry_le_mag a _)
  calc
    _ ≤ content v*mag (normal v) := Nat.mul_le_mul_right _ div
    _ = (v i).natAbs := z
    _ = (HBMTranslatedPlaneLattice.det (project i x) (project i y)).natAbs := by rw [proj_det]
    _ ≤ 2*HBMTranslatedPlaneLattice.ht (project i x)*HBMTranslatedPlaneLattice.ht (project i y) := HBMTranslatedPlaneLattice.det_bound ..
    _ ≤ 2*W*W := Nat.mul_le_mul (Nat.mul_le_mul_left _ ((h x).trans wx)) ((h y).trans wy)
    _ = _ := by ring

#print axioms magnitude
#print axioms orthogonal
#print axioms shell_size
end ThreeCubesResearch.HBMTranslatedNormalShell

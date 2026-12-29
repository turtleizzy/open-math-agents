import Dec29FXMeshBasis

/-! The two congruence lattices attached to a primitive direction. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride

def dir (a b : ℤ) : Vec := ![a,b,1]

def tag (q : ℕ) (a b : ℤ) (v : Vec) : ZMod q × ZMod q :=
  ((↑(v 0 - a*v 2) : ZMod q), (↑(v 1 - b*v 2) : ZMod q))

def line (q : ℕ) (a b : ℤ) (v : Vec) : Prop := tag q a b v = 0

def ortho (q : ℕ) (a b : ℤ) (v : Vec) : Prop := (q:ℤ) ∣ dot v (dir a b)

def separated (q : ℕ) (a b D : ℤ) : Prop :=
  ∀ v, line q a b v → v ≠ 0 → (q:ℤ)^2 ≤ (D * sz v)^3

def basis (q : ℕ) (a b : ℤ) (v : Vec) : Vec :=
  ![(q:ℤ)*v 0 + a*v 2,(q:ℤ)*v 1 + b*v 2,v 2]

variable {u v w : Vec} {a b : ℤ} {q : ℕ}

theorem tag_sub (q : ℕ) (a b : ℤ) (u v : Vec) :
    tag q a b (u-v) = tag q a b u - tag q a b v := by
  ext <;> simp [tag] <;> ring

theorem tag_add (q : ℕ) (a b : ℤ) (u v : Vec) :
    tag q a b (u+v) = tag q a b u + tag q a b v := by
  ext <;> simp [tag] <;> ring

theorem tag_smul (q : ℕ) (a b t : ℤ) (u : Vec) :
    tag q a b (t • u) = t • tag q a b u := by
  ext <;> simp [tag,zsmul_eq_mul] <;> ring

theorem tag_reduced (q : ℕ) (a b i j k : ℤ) (x : Vec)
    (hu : line q a b u) (hv : line q a b v) (hw : line q a b w) :
    tag q a b (x - (i • u + j • v + k • w)) = tag q a b x := by
  unfold line at hu hv hw
  simp only [tag_sub,tag_add,tag_smul,hu,hv,hw,smul_zero,add_zero,sub_zero]

theorem line_iff : line q a b u ↔ (q:ℤ) ∣ u 0 - a*u 2 ∧ (q:ℤ) ∣ u 1 - b*u 2 := by
  simp only [line,tag,Prod.mk_eq_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem basis_line (q : ℕ) (a b : ℤ) (x : Vec) : line q a b (basis q a b x) := by
  simp [line_iff,basis]

theorem line_basis (h : line q a b u) : ∃ k : Vec, u=basis q a b k := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := line_iff.mp h
  refine ⟨![x,y,u 2],?_⟩
  ext i
  fin_cases i <;> simp [basis] <;> omega

theorem basis_inj (hq : 0 < q) (a b : ℤ) : Function.Injective (basis q a b) := by
  intro u v e
  have z := congrFun e 2
  simp [basis] at z
  ext i
  have hi := congrFun e i
  fin_cases i <;> simp [basis,z,hq.ne'] at hi ⊢ <;> assumption

theorem scaled_basis (q : ℕ) (a b t : ℤ) (v : Vec) :
    basis q a b (t • v) = t • basis q a b v := by
  ext i
  fin_cases i <;> simp [basis] <;> ring

theorem basis_det (q : ℕ) (a b : ℤ) (u v w : Vec) :
    det (basis q a b u) (basis q a b v) (basis q a b w) = (q:ℤ)^2*det u v w := by
  simp [basis,det,dot,cross]
  ring

theorem line_cross (hu : line q a b u) (hv : line q a b v) :
    ∃ w : Vec, cross u v = (q:ℤ) • w ∧ ortho q a b w := by
  obtain ⟨x,rfl⟩ := line_basis hu
  obtain ⟨y,rfl⟩ := line_basis hv
  let c := cross x y
  refine ⟨![c 0,c 1,(q:ℤ)*c 2 - a*c 0 - b*c 1],?_,?_⟩
  · ext i
    fin_cases i <;> simp [c,basis,cross] <;> ring
  · refine ⟨c 2,?_⟩
    simp [dot,dir]
    ring

theorem det_div (hu : ortho q a b u) (hv : ortho q a b v) (hw : ortho q a b w) :
    (q:ℤ) ∣ det u v w := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨z,hz⟩ := hw
  refine ⟨(v 0*w 1-v 1*w 0)*x+(w 0*u 1-w 1*u 0)*y+(u 0*v 1-u 1*v 0)*z,?_⟩
  simp [det,dot,cross,dir] at *
  linear_combination (v 0*w 1-v 1*w 0)*hx+(w 0*u 1-w 1*u 0)*hy+
    (u 0*v 1-u 1*v 0)*hz

theorem ortho_sum (hu : ortho q a b u) (hv : ortho q a b v) (hw : ortho q a b w)
    (i j k : ℤ) : ortho q a b (i • u + j • v + k • w) := by
  unfold ortho at *
  rw [show dot (i • u + j • v + k • w) (dir a b) =
    i*dot u (dir a b)+j*dot v (dir a b)+k*dot w (dir a b) by simp [dot];ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _))
    (dvd_mul_of_dvd_right hw _)

theorem cyclic_det (u v w : Vec) : det (cross v w) (cross w u) (cross u v) =
    det u v w ^ 2 := by
  simp [det,dot,cross]
  ring

theorem det_scale (u v w : Vec) (q : ℤ) :
    det (q • u) (q • v) (q • w) = q^3*det u v w := by
  simp [det,dot,cross]
  ring

#print axioms line_cross
#print axioms det_div
#print axioms cyclic_det

end ThreeCubesResearch.FX.Mesh

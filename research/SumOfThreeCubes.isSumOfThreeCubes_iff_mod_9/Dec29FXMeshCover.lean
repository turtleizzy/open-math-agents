import Dec29FXMeshPlane

/-! Short bases of a sublattice give covering and separation for the tangent congruence. -/
namespace ThreeCubesResearch.FX.Mesh

open ThreeCubesResearch.Stride

variable {q : ℕ} {a b D L R : ℤ} {u v w : Vec}

def frame (P : Vec → Prop) (R : ℤ) :=
  ∃ u v w, P u ∧ P v ∧ P w ∧ sz u ≤ R ∧ sz v ≤ R ∧ sz w ≤ R ∧ det u v w ≠ 0

theorem short_frame [NeZero q] (h : separated q a b D) (hd : 0 < D)
    (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) (hi : L^3 ≤ 8*(q:ℤ)) :
    frame (line q a b) (G D * L^2) := by
  have pick := escape h hd lp lo hi
  obtain ⟨u,hu,su,nu⟩ := pick ![0,0,1] (by
    intro e; have t := congrFun e 2; simp at t)
  simp [dot] at nu
  obtain ⟨v,hv,sv,nv⟩ := pick ![0,-u 2,u 1] (by
    intro e;have t := congrFun e 1;simp [nu] at t)
  have ne : cross u v ≠ 0 := by
    intro e
    apply nv
    have t := congrFun e 0
    simp [dot,cross] at t ⊢
    linear_combination t
  obtain ⟨w,hw,sw,nw⟩ := pick _ ne
  exact ⟨u,v,w,hu,hv,hw,su,sv,sw,nw⟩

def C (D : ℤ) := 16 * G D ^ 2

theorem ortho_frame (hq : 0 < q) (h : separated q a b D) (hd : 0 < D)
    (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) (hi : L^3 ≤ 8*(q:ℤ)) :
    frame (ortho q a b) (C D * L) := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u,v,w,hu,hv,hw,su,sv,sw,nw⟩ := short_frame h hd lp lo hi
  obtain ⟨x,ex,hx⟩ := line_cross hv hw
  obtain ⟨y,ey,hy⟩ := line_cross hw hu
  obtain ⟨z,ez,hz⟩ := line_cross hu hv
  have p : (0:ℤ) < q := by omega
  have small {r u v : Vec} (e : cross u v = (q:ℤ) • r)
      (s : sz u ≤ G D * L^2) (t : sz v ≤ G D * L^2) : sz r ≤ C D * L := by
    have low := cross_sz u v
    rw [e,sc_sz,abs_of_pos p] at low
    apply le_of_mul_le_mul_left _ p
    apply low.trans
    have m := mul_le_mul s t (sz_nonneg _) ((sz_nonneg _).trans s)
    have k := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ G D^2 * L)
    unfold C
    linarith
  refine ⟨x,y,z,hx,hy,hz,small ex sv sw,small ey sw su,small ez su sv,?_⟩
  intro eq
  have t := cyclic_det u v w
  rw [ex,ey,ez,det_scale,eq,mul_zero] at t
  exact (pow_ne_zero 2 nw) t.symm

theorem frame.reduce (h : frame (ortho q a b) R) (x : Vec) :
    ∃ w, ortho q a b w ∧ sz (x - (q:ℤ) • w) ≤ 3*q*R := by
  obtain ⟨u,v,w,hu,hv,hw,su,sv,sw,ne⟩ := h
  by_cases p : q=0
  · have dt := det_div hu hv hw
    rw [p,Nat.cast_zero,zero_dvd_iff] at dt
    exact (ne dt).elim
  have nz : det ((q:ℤ) • u) ((q:ℤ) • v) ((q:ℤ) • w) ≠ 0 := by
    rw [det_scale]
    exact mul_ne_zero (by positivity) ne
  have sm {u : Vec} (s : sz u ≤ R) : sz ((q:ℤ) • u) ≤ q*R := by
    rw [sc_sz,abs_of_nonneg (by positivity : (0:ℤ) ≤ q)]
    exact mul_le_mul_of_nonneg_left s (by positivity)
  obtain ⟨i,j,k,t⟩ := Mesh.reduce _ _ _ nz (sm su) (sm sv) (sm sw) x
  refine ⟨_,ortho_sum hu hv hw i j k,?_⟩
  rw [mul_assoc,smul_add,smul_add,smul_comm (q:ℤ) i,smul_comm (q:ℤ) j,smul_comm (q:ℤ) k]
  exact t

theorem frame.shortest (h : frame (ortho q a b) R) {x : Vec}
    (a1 : ortho q a b x) (nz : x ≠ 0) :
    (q:ℤ) ≤ 6*R^2*sz x := by
  obtain ⟨u,v,w,hu,hv,hw,su,sv,sw,ne⟩ := h
  have z : 0 ≤ R := (sz_nonneg _).trans su
  have one {i j : Vec} (s : sz i ≤ R) (t : sz j ≤ R)
      (p : ortho q a b i) (b1 : ortho q a b j) (e : det i j x ≠ 0) :
      (q:ℤ) ≤ 6*R^2*sz x := by
    have d := Int.le_of_dvd (abs_pos.mpr e) ((dvd_abs ..).mpr (det_div p b1 a1))
    have m := mul_le_mul s t (sz_nonneg _) z
    exact d.trans ((det_sz _ _ _).trans
      (by linarith [mul_le_mul_of_nonneg_right m (sz_nonneg x)]))
  by_contra bad
  have a2 : det u v x=0 := by by_contra e;exact bad (one su sv hu hv e)
  have a3 : det w u x=0 := by by_contra e;exact bad (one sw su hw hu e)
  have a4 : det v w x=0 := by by_contra e;exact bad (one sv sw hv hw e)
  obtain ⟨i,hi⟩ := exists_coord nz
  apply mul_ne_zero ne hi
  rw [cramer,show det x v w=det v w x by simp [det,dot,cross];ring,
    show det u x w=det w u x by simp [det,dot,cross];ring,a2,a3,a4]
  ring

theorem short_tangent (hq : 0 < q) (h : separated q a b D) (hd : 0 < D)
    (lp : 1 ≤ L) (lo : (q:ℤ) ≤ L^3) (hi : L^3 ≤ 8*(q:ℤ))
    {x : Vec} (mem : ortho q a b x) (nz : x ≠ 0) :
    L ≤ 48*(C D)^2*sz x := by
  have t := (ortho_frame hq h hd lp lo hi).shortest mem nz
  apply le_of_mul_le_mul_left _ (by positivity : 0 < L^2)
  linarith

#print axioms ortho_frame
#print axioms frame.reduce
#print axioms short_tangent

end ThreeCubesResearch.FX.Mesh

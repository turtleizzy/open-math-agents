import Dec29FXQuadTrace

/-! Determinant tests for a common congruence line and for four short representatives. -/
namespace ThreeCubesResearch.FX.Rigid
open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

variable {P v w x y z : Vec} {q : ℕ} {a b c n R : ℤ}

theorem triple_line (hx : Mesh.congr q x (a • P))
    (hy : Mesh.congr q y (b • P)) (hz : Mesh.congr q z (c • P)) :
    (q:ℤ)^2 ∣ det x y z := by
  unfold Mesh.congr at hx hy hz
  choose X hX using hx
  choose Y hY using hy
  choose Z hZ using hz
  have ex : x = a • P + (q:ℤ) • X := sub_eq_iff_eq_add'.mp (funext hX)
  have ey : y = b • P + (q:ℤ) • Y := sub_eq_iff_eq_add'.mp (funext hY)
  have ez : z = c • P + (q:ℤ) • Z := sub_eq_iff_eq_add'.mp (funext hZ)
  refine ⟨a*det P Y Z + b*det X P Z + c*det X Y P + (q:ℤ)*det X Y Z,?_⟩
  simp [ex,ey,ez,det,cross,dot]
  ring

theorem triple_low (hx : Mesh.congr q x (a • P))
    (hy : Mesh.congr q y (b • P)) (hz : Mesh.congr q z (c • P))
    (ne : det x y z ≠ 0) : (q:ℤ)^2 ≤ 6*sz x*sz y*sz z :=
  (Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs ..).mpr (triple_line hx hy hz))).trans
    (det_sz x y z)

theorem det_normal (v x y z : Vec) (i : Fin 3) :
    v i*det x y z = dot v x*cross y z i + dot v y*cross z x i +
      dot v z*cross x y i := by
  fin_cases i <;> simp [det,cross,dot] <;> ring

theorem four_raises (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (base : (q:ℤ)^2 ∣ cube w-n)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n) (hz : (q:ℤ)^2 ∣ cube z-n)
    (cx : Mesh.congr q x w) (cy : Mesh.congr q y w) (cz : Mesh.congr q z w)
    (nv : v ≠ 0) (hv : Mesh.congr q v (a • Grad w))
    (ne : det (x-w) (y-w) (z-w) ≠ 0)
    (bw : sz w ≤ R) (bx : sz x ≤ R) (by' : sz y ≤ R) (bz : sz z ≤ R) :
    (q:ℤ)^2 ≤ 6*sz v*R := by
  by_contra! small
  have eq (u : Vec) (hu : (q:ℤ)^2 ∣ cube u-n) (cu : Mesh.congr q u w)
      (bu : sz u ≤ R) : dot v (u-w) = 0 := by
    have e := Quad.compare_one hq h3 base hu cu hv
      (by nlinarith [sz_nonneg v] : 3*sz v*(sz u+sz w) < (q:ℤ)^2)
    rw [show dot v (u-w) = dot v u-dot v w by simp [dot];ring, e,sub_self]
  obtain ⟨i,hi⟩ := exists_coord nv
  apply mul_ne_zero hi ne
  rw [det_normal,eq x hx cx bx,eq y hy cy by',eq z hz cz bz]
  simp

#print axioms triple_line
#print axioms triple_low
#print axioms det_normal
#print axioms four_raises
end ThreeCubesResearch.FX.Rigid

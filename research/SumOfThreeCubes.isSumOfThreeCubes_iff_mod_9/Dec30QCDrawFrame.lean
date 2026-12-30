import Dec30QCDrawEscape

/-! Passing from a separated projective line to a short lift without a unit-coordinate hypothesis. -/
namespace ThreeCubesResearch.QC

open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh

namespace Draw

variable {q : ℕ} {a b D H L : ℤ} {u v n : Vec}

theorem tangent_frame (hq : 0 < q) (h : 0 < H) (d : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (enough : 16*(q:ℤ) ≤ H*D)
    (wide : Wide q a b D) :
    frame (ortho q a b) H := by
  have pick (n : Vec) := Draw.escape hq h d small enough wide (n:=n)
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

theorem transfer (e : line q a b (Grad u)) (x : Vec) :
    (q:ℤ) ∣ polar x u-u 2^2*dot x (dir a b) := by
  obtain ⟨s,t⟩ := line_iff.mp e
  have z := dvd_add (dvd_mul_of_dvd_right s (x 0)) (dvd_mul_of_dvd_right t (x 1))
  rw [show polar x u - u 2^2*dot x (dir a b) =
      x 0*(Grad u 0 - a*Grad u 2) + x 1*(Grad u 1 - b*Grad u 2) by
      simp [polar,dot,dir,Grad]; ring]
  exact z

theorem reverse_transfer {m : ℤ} (e : line q a b (Grad u))
    (s : (q:ℤ) ∣ cube u - m) (d : (q:ℤ) ∣ 3*polar v u) :
    ortho q a b ((3*m) • v) := by
  let w := dot v (dir a b)
  have t : (q:ℤ) ∣ 3*u 2^2*w := by
    rw [show 3*u 2^2*w = 3*polar v u-3*(polar v u-u 2^2*dot v (dir a b)) by
      unfold w;ring]
    exact dvd_sub d (dvd_mul_of_dvd_right (transfer e v) _)
  have r := transfer e u
  rw [show polar u u=cube u by simp [polar,cube];ring] at r
  have k := dvd_sub r s
  rw [show cube u-u 2^2*dot u (dir a b)-(cube u-m) =
    m-u 2^2*dot u (dir a b) by ring] at k
  unfold ortho
  rw [show dot ((3*m) • v) (dir a b) =
      3*u 2^2*w*dot u (dir a b) + 3*w*(m-u 2^2*dot u (dir a b)) by
      simp [w,dot];ring]
  exact dvd_add (dvd_mul_of_dvd_left t _) (dvd_mul_of_dvd_right k _)

theorem short_cube {m : ℤ} (hq : 0 < q) (h : 0 < H) (d : 0 < D)
    (small : D^3 ≤ (q:ℤ)^2) (enough : 16*(q:ℤ) ≤ H*D)
    (wide : Wide q a b D) (e : line q a b (Grad u)) (hit : (q:ℤ)^2 ∣ cube u-m) :
    ∃ T, FX.Mesh.congr q T u ∧ (q:ℤ)^2 ∣ cube T-m ∧ sz T ≤ 3*q*H := by
  obtain ⟨w,tw,sw⟩ := (tangent_frame hq h d small enough wide).reduce u
  refine ⟨u-(q:ℤ) • w,?_,?_,sw⟩
  · intro i
    simp
  · rw [sub_eq_add_neg u,←smul_neg]
    apply (hit_move hq hit _).mpr
    rw [show polar (-w) u= -(polar w u) by simp [polar];ring]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr
      ((dvd_sub_left (dvd_mul_of_dvd_right tw _)).mp (transfer e w))) _

#print axioms short_cube
#print axioms reverse_transfer

end Draw

end ThreeCubesResearch.QC

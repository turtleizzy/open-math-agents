import Dec30QCLocalGuide

/-! A recovered point has numerator height controlled by the square root of the primitive direction height. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Point (n t : ℤ) (W A : Vec) (D : ℤ) : Prop where
  dn : D ≠ 0
  red : Axes.Reduced D A
  level : cube A=n*D^3
  nn : n ≠ 0
  plane : dot W A=D*t
  direction : ∃ x, x ∣ n ∧ Grad A=x • W

theorem guide_direction (tn : t ≠ 0) (d : Axes.Reduced D A)
    (h : cube A=n*D^3) (u : dot R W=1)
    (e : ∀ i, n*D^2*W i=t*A i^2) : ∃ x, x ∣ n ∧ Grad A=x • W := by
  have z : t • Grad A=(n*D^2) • W := funext (fun i => (e i).symm)
  have g := congrArg (dot R) z
  rw [MeshContact.dot_scale,MeshContact.dot_scale,u,mul_one] at g
  have w : Grad A=dot R (Grad A) • W := by
    ext i
    apply mul_left_cancel₀ tn
    rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,g]
    exact (e i).symm
  let m := dot R (Grad A)
  have v (i : Fin 3) : m ∣ A i^2 := ⟨W i,congrFun w i⟩
  have co : IsCoprime m D := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.coprime_of_dvd'
    intro p hp k y
    obtain ⟨i,b⟩ := d p hp (Int.natCast_dvd.mpr y)
    exact (b ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
      ((Int.natCast_dvd.mpr k).trans (v i)))).elim
  refine ⟨m,?_,w⟩
  apply co.pow_right.dvd_of_dvd_mul_right (z:=D^3)
  rw [← h,show cube A=dot A (Grad A) by simp [cube,dot,Grad]; ring]
  exact Seven.dot_dvd _ v

theorem Guide.recover (s : Guide n t p i h W U) (y : 0 < h) (k : 60*h+j ≤ i)
    (b : 250*h < j) : ∃ A D, Point n t W A D ∧ Raw p j (60*h) U A D := by
  obtain ⟨A,D,r⟩ := s.raw y (by omega)
  obtain ⟨P,E,m,d⟩ := r.reduce k
  have e : cube U ≡ n [ZMOD (p:ℤ)^j] := s.level.of_dvd (pow_dvd_pow _ (by omega))
  have u : h ≤ 60*h := by omega
  have l := m.level (s.hn.mono u) e (by omega)
  have g := m.grad (s.hw.mono u) (s.hn.mono u) (s.ht.mono u)
    (s.match_grad.down (by omega)) (by omega)
  obtain ⟨R,y0⟩ := s.unit
  have w := guide_direction (s.tn (by omega)) d l y0 g
  exact ⟨P,E,⟨m.nz,d,l,s.nn,m.linear (s.hw.mono u) (s.ht.mono u) s.plane (by omega),w⟩,m⟩

#print axioms guide_direction
#print axioms Guide.recover
theorem Point.height (e : Point n t W A D) (a : Fit p i n) (w : Box p j W)
    (s : i+j ≤ k*2) : Box p k A ∧ Fit p (k+1) D := by
  obtain ⟨x,d,h⟩ := e.direction
  have g : Box p k A := by
    intro m
    have r : Fit p (i+j) (A m^2) := by
      rw [show A m^2=x*W m from congrFun h m]
      exact (a.divisor e.nn d).mul (w m)
    exact r.root s (by decide)
  have u : D^3 ∣ cube A := e.level.symm ▸ dvd_mul_left _ _
  have n : cube A ≠ 0 := e.level.symm ▸ mul_ne_zero e.nn (pow_ne_zero 3 e.dn)
  exact ⟨g,(g.cube.divisor n u).root (by omega) (by decide)⟩

theorem Point.normal (e : Point n t W A D) (V : Vec) (u : dot W V=0) :
    polar V A=0 := by
  obtain ⟨x,_,h⟩ := e.direction
  change dot V (Grad A)=0
  rw [h,MeshContact.dot_scale,show dot V W=dot W V by unfold dot;ring,u,mul_zero]

#print axioms Point.height
#print axioms Point.normal

end
end Local

end ThreeCubesResearch.QC

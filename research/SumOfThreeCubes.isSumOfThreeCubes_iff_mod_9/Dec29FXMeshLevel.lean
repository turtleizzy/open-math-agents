import Dec29FXMeshCover

/-! A finite lifting theorem at a uniformly separated normalized gradient. -/
namespace ThreeCubesResearch.FX.Mesh
open ThreeCubesResearch.Stride

def Grad (x : Vec) : Vec := fun i => x i ^ 2

structure Level (q : ℕ) (n D a b : ℤ) (x : Vec) : Prop where
  pos : 0 < q
  width : 0 < D
  sep : separated q a b D
  unit : IsCoprime (q:ℤ) (x 2)
  line : Mesh.line q a b (Grad x)
  hit : (q:ℤ)^2 ∣ cube x - n

def congr (q : ℕ) (x y : Vec) := ∀ i, (q:ℤ) ∣ x i-y i

variable {q : ℕ} {n a b D : ℤ} {x y w : Vec}

theorem congr.grad (e : congr q x y) : congr q (Grad x) (Grad y) := by
  intro i
  rw [Grad,Grad,sq_sub_sq]
  exact dvd_mul_of_dvd_right (e i) _

theorem congr.subst (e : congr q x y) (h : line q a b x) : line q a b y := by
  obtain ⟨u,v⟩ := line_iff.mp h
  rw [line_iff]
  have move (i : Fin 3) (t : ℤ) (m : (q:ℤ) ∣ x i - t*x 2) :
      (q:ℤ) ∣ y i - t*y 2 := by
    rw [show y i - t*y 2=x i - t*x 2 - (x i-y i) + t*(x 2-y 2) by ring]
    exact dvd_add (dvd_sub m (e i)) (dvd_mul_of_dvd_right (e 2) _)
  exact ⟨move 0 a u,move 1 b v⟩

theorem congr.pairing (e : congr q x y) (v : Vec) :
    (q:ℤ) ∣ dot v x-dot v y := by
  rw [show dot v x-dot v y=
    v 0*(x 0-y 0)+v 1*(x 1-y 1)+v 2*(x 2-y 2) by unfold Stride.dot;ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (e 0) _) (dvd_mul_of_dvd_right (e 1) _))
    (dvd_mul_of_dvd_right (e 2) _)

theorem normal (h : Level q n D a b x) :
    congr q (Grad x) (x 2^2 • dir a b) := by
  obtain ⟨u,v⟩ := line_iff.mp h.line
  unfold Grad at u v
  intro i
  fin_cases i <;> simp [Grad,dir] <;> first | rw [mul_comm ((x 2)^2)]; assumption

theorem tangent (h : Level q n D a b x) (w : Vec) :
    ortho q a b w ↔ (q:ℤ) ∣ polar w x := by
  have s := (normal h).pairing w
  rw [show dot w (Grad x) = polar w x by rfl,
      show dot w (x 2^2 • dir a b)=x 2^2*dot w (dir a b) by simp [dot];ring] at s
  have f : IsCoprime (q:ℤ) (x 2^2) := h.unit.pow_right
  constructor
  · intro hw
    exact (dvd_sub_left (dvd_mul_of_dvd_right hw _)).mp s
  intro hw
  exact f.dvd_of_dvd_mul_left ((dvd_sub_right hw).mp s)

theorem taylor (x w : Vec) (r : ℤ) :
    cube (x+r • w)-cube x=r*(3*polar w x + r*(3*polar x w + r*cube w)) := by
  simp [cube,polar]
  ring

theorem hit_move (hq : 0 < q) (base : (q:ℤ)^2 ∣ cube x-n) (w : Vec) :
    (q:ℤ)^2 ∣ cube (x+(q:ℤ) • w)-n ↔ (q:ℤ) ∣ 3*polar w x := by
  rw [←dvd_sub_left base,sub_sub_sub_cancel_right,taylor,sq,
    mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0),dvd_add_left (dvd_mul_right _ _)]

theorem short_level (h : Level q n D a b x) :
    ∃ T, congr q T x ∧ (q:ℤ)^2 ∣ cube T-n ∧
      sz T^3 ≤ 8*(3*C D)^3*(q:ℤ)^4 := by
  obtain ⟨L,lp,lo,hi⟩ := cube_root q (by exact_mod_cast h.pos)
  have frame := ortho_frame h.pos h.sep h.width lp lo hi
  obtain ⟨w,tw,sw⟩ := frame.reduce x
  refine ⟨x-(q:ℤ) • w,?_,?_,?_⟩
  · intro i
    simp
  · rw [sub_eq_add_neg x,←smul_neg]
    apply (hit_move h.pos h.hit _).mpr
    rw [show polar (-w) x= -(polar w x) by simp [polar];ring]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr ((tangent h w).mp tw)) _
  · have l := pow_le_pow_left₀ (sz_nonneg _) sw 3
    have e := mul_le_mul_of_nonneg_left hi
      (show (0:ℤ) ≤ (3*C D)^3*(q:ℤ)^3 by unfold C G;positivity)
    linarith

#print axioms tangent
#print axioms short_level

end ThreeCubesResearch.FX.Mesh

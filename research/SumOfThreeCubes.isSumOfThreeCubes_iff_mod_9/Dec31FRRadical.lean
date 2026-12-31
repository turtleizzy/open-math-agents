import Dec31FRDetect

/-! Recover the three rational coordinates from a fixed gradient direction.
A zero entry is handled without dividing by that entry. -/
namespace ThreeCubesResearch.FR

open Stride XS MeshSharp
set_option maxHeartbeats 900000

structure Sample (m : ℕ) (n D : ℤ) (A Z : Vec) : Prop where
  level : (m:ℤ) ∣ cube Z - n
  squares : ∀ i, (m:ℤ) ∣ A i - D * Z i ^ 2

structure Data (M : ℕ) (n D : ℤ) (A : Vec) : Prop where
  frame : Frame M
  den : D ≠ 0
  dc : Cost (cap M) 1 D
  nc : Cost (cap M) 1 n
  ac : ∀ i, Cost (cap M) 1 (A i)
  small : ∀ i, 3 * |A i| ≤ (M:ℤ)^2
  localPoint : ∀ p : ℕ, p.Prime → p ≤ M → ∃ Z, Sample (high M p) n D A Z

structure Ratio (M : ℕ) (n D : ℤ) (A : Vec) (i : Fin 3) (u v : ℤ) : Prop where
  vn : v ≠ 0
  uc : Cost (cap M) 20 u
  vc : Cost (cap M) 20 v
  square : D*u^2 = A i*v^2
  atPoint : ∀ m Z, Sample m n D A Z → (m:ℤ) ∣ A i*(u-v*Z i)

variable {M p m : ℕ} {n D u v : ℤ} {Z A : Vec} {i : Fin 3}

theorem Sample.formulas (s : Sample m n D A Z) (i : Fin 3) :
    (m:ℤ) ∣ splitValue n D (A i) (A (i+1)) (A (i+2)) -
      4*n*D^2*A i*splitFactor n D (A i) (A (i+1)) (A (i+2))*Z i ∧
    (m:ℤ) ∣ 2*(n^2*D^3-A (i+1)^3)*(n^2*D^3-A (i+2)^3) -
      D^3*splitFactor n D (A i) (A (i+1)) (A (i+2))*
        (n+Z (i+1)^3)*(n+Z (i+2)^3) := by
  have t := s.level
  rw [cube_rot Z i] at t
  exact modular_radical m t (s.squares i) (s.squares _) (s.squares _)

theorem Data.nonsingular (d : Data M n D A) (hn : ¬ Represented n) (i : Fin 3) :
    splitFactor n D (A i) (A (i+1)) (A (i+2)) ≠ 0 := by
  intro l
  apply mul_ne_zero (mul_ne_zero (by decide : (2:ℤ)≠0) (forbidden hn d.den (A (i+1))))
    (forbidden hn d.den (A (i+2)))
  have h := (sizes d.frame.cap_big d.nc d.dc (d.ac i) (d.ac (i+1)) (d.ac (i+2))).1
  apply d.frame.cap_force _ h (by decide)
  intro p hp lp
  obtain ⟨Z,e⟩ := d.localPoint p hp lp
  simpa only [l,mul_zero,zero_mul,sub_zero] using (e.formulas i).2

theorem Data.ratio (d : Data M n D A) (hn : ¬ Represented n) (i : Fin 3) :
    ∃ u v, Ratio M n D A i u v := by
  have h : 2 ≤ cap M := by have := d.frame.cap_big; omega
  by_cases z : A i = 0
  · refine ⟨0,1,one_ne_zero,?_,?_,by simp [z],fun m Z e => by simp [z]⟩
    · exact (single (x:=0) (by simp;omega)).raise h (by decide)
    exact (single (x:=1) (by simp;omega)).raise h (by decide)
  let u := splitValue n D (A i) (A (i+1)) (A (i+2))
  let v := 4*n*D^2*A i*splitFactor n D (A i) (A (i+1)) (A (i+2))
  have vn : v ≠ 0 := by
    unfold v
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (nz_of_absent hn))
        (pow_ne_zero 2 d.den)) z) (d.nonsingular hn i)
  obtain ⟨vc,uc⟩ := (sizes d.frame.cap_big d.nc d.dc (d.ac i) (d.ac (i+1)) (d.ac (i+2))).2
  refine ⟨u,v,vn,uc,vc,?_,fun m Z e => dvd_mul_of_dvd_right (e.formulas i).1 _⟩
  apply sub_eq_zero.mp
  apply d.frame.cap_force _ ((d.dc.mul (uc.pow 2)).minus ((d.ac i).mul (vc.pow 2)) h)
    (by decide)
  intro p hp lp
  obtain ⟨Z,e⟩ := d.localPoint p hp lp
  have w : (high M p:ℤ) ∣ u-v*Z i := (e.formulas i).1
  rw [show D*u^2 - A i*v^2 = (D*(u+v*Z i))*(u-v*Z i)-(A i-D*Z i^2)*v^2 by ring]
  exact dvd_sub (dvd_mul_of_dvd_right w _) (dvd_mul_of_dvd_left (e.squares i) _)

#print axioms Data.ratio

end ThreeCubesResearch.FR

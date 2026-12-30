import Dec30QCCoxSeparate

/-! Recovering a scaled sum of cubes and every divisibility needed for the common scale. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

theorem NE_right (n a : ℤ) (q : Eis) (D : Vec ℤ) (E : Vec Eis) :
    N n (sc (a^2*q.norm) (mul n D (R n E)))=
      (a^2*N n D)*((a:Eis)^2*q.norm*star q*N (n:Eis) E).norm := by
  rw [norm_sc,norm_mul,norm_R]
  simp only [map_mul,map_pow,norm_intCast,Int.cast_id,norm_star]
  ring

theorem NE_left (n a b : ℤ) (A : Vec ℤ) (B : Vec Eis) :
    N n (sc (b^2*a) (mul n A (R n B)))=
      (b^2*N n A)*(b^4*(a^3*(N (n:Eis) B).norm)) := by
  rw [norm_sc,norm_mul,norm_R]
  ring

theorem beta_div {X Z a : ℤ} {u : Eis} (h : (a:Eis)^2*u=beta X Z) :
    a^2 ∣ X ∧ a^2 ∣ Z := by
  rw [←Int.cast_pow] at h
  exact ⟨⟨u.re,by simpa [beta,-Int.cast_pow] using congrArg re h.symm⟩,
    ⟨u.im,by simpa [beta,-Int.cast_pow] using congrArg im h.symm⟩⟩

variable {n a d X Y Z : ℤ} {q : Eis} {j : Block}

structure Scaled (n a : ℤ) (q : Eis) (j : Block) (X Y Z d : ℤ) : Prop where
  first : sc (q.norm^2*a) (mul n j.A (R n j.B))=lineVec X d
  second : sc (a^2*q.norm) (mul n j.D (R n j.E))=lineVec Y d
  p : q.norm^2*N n j.A=Y+Z
  r : a^2*N n j.D=X+Z
  gamma : (a:Eis)^2*q.norm*star q*N (n:Eis) j.E=beta X Z

theorem scaled (h : Quad n a q j) :
    ∃ X Y Z, Scaled n a q j X Y Z (q.norm^2*a*mark n j) := by
  obtain ⟨X,Y,Z,r,t,p,u,g⟩ := (view h).read
  exact ⟨X,Y,Z,r,t,p,u,g⟩

theorem Scaled.cube_eq (h : Scaled n a q j X Y Z d) : X^3+Y^3+Z^3=n*d^3 := by
  have e := NE_right n a q j.D j.E
  rw [h.second,h.r,h.gamma] at e
  exact cube e

theorem Scaled.cleared (h : Scaled n a q j X Y Z d)
    (hn : ¬∃ i : ℤ, i^3=n) (hd : d ≠ 0) (hg : IsCoprime (6*a) q.norm) :
    let k := a^2*q.norm^2
    k ∣ X ∧ k ∣ Y ∧ k ∣ Z ∧ k ∣ d := by
  let F := mul n j.A (R n j.B)
  let G := mul n j.D (R n j.E)
  have hx : q.norm^2*a*F.r= -X := congrArg Vec.r h.first
  have hy : a^2*q.norm*G.r= -Y := congrArg Vec.r h.second
  have u : q.norm^2*a*F.s=d := congrArg Vec.s h.first
  have v : a^2*q.norm*G.s=d := congrArg Vec.s h.second
  have c : IsCoprime (a^2) (q.norm^2) := hg.of_mul_left_right.pow
  obtain ⟨ax,az⟩ := beta_div (a:=a) (u:=(q.norm:Eis)*star q*N (n:Eis) j.E)
    (X:=X) (Z:=Z) (by rw [←_root_.mul_assoc,←_root_.mul_assoc,h.gamma])
  have e := NE_left n a q.norm j.A j.B
  rw [h.first,h.p] at e
  obtain ⟨by',bz⟩ := separate_norm hn hd hg.of_mul_left_left h.cube_eq
    ⟨_,h.p.symm⟩ e (dvd_mul_right _ _)
  exact ⟨c.mul_dvd ax ⟨-a*F.r,by linear_combination hx⟩,
    c.mul_dvd ⟨-q.norm*G.r,by linear_combination hy⟩ by',c.mul_dvd az bz,
    c.mul_dvd ⟨q.norm*G.s,by linear_combination -v⟩ ⟨a*F.s,by linear_combination -u⟩⟩

#print axioms scaled
#print axioms Scaled.cube_eq
#print axioms Scaled.cleared

end Cox

end ThreeCubesResearch.QC

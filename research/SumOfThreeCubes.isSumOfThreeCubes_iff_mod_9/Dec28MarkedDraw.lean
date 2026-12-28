import Dec28MarkedCRT
import Dec28BalancePath

/-! Realize every requested transfer at the prescribed seed residue. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}

theorem Seed.draw (s : Seed n P k C D U) (r : Range n P M) (h : BaseResidue n P β)
    (l : Local n C D (4*M) T) :
    ∃ a b : ℤ, 0<a ∧ ∀ i : ℕ, let t := a*i+b
      β ≡ t [ZMOD 4*M] ∧ ∃ Y d : ℤ,
        Row n C D (A n C D*t) Y d T (single n C D t U) U := by
  obtain ⟨dp,dv,dl⟩ := s.support r
  obtain ⟨q,hq⟩ := l.root
  obtain ⟨j,ej,cj⟩ := l.phase
  obtain ⟨w,ew⟩ := root_lift s.data.square hq ej cj
  obtain ⟨z,dz⟩ := s.data.root
  have mp := r.pos
  obtain ⟨a,b,ap,path⟩ := inner_crt dp l.pos (by positivity : 0<4*(M:ℤ))
    (s.data.coprime_A.of_isCoprime_of_dvd_left dv) dl
    (l.sep.of_mul_right_left.of_mul_right_left.of_isCoprime_of_dvd_right dv)
    l.sep.of_mul_right_left.of_mul_right_right l.sep.of_mul_right_right z w β
  refine ⟨a,b,ap,?_⟩
  intro i
  obtain ⟨et,ez,em⟩ := path i
  have dr := s.combine (h.trans r (et.of_dvd (dvd_mul_left ..)))
    ((((ez.pow 2).mul_left 3).add_left C).dvd_iff.mp (dvd_trans dv dz))
  obtain ⟨y,g,f,_,_⟩ := s.data.single_row dr
  have dm := ew _ em
  rw [f.factor,map_one,mul_one,←mul_assoc] at dm
  obtain ⟨u,hu⟩ := l.more.2.dvd_of_dvd_mul_left dm
  exact ⟨et,y,u,f.transfer u hu⟩

#print axioms Seed.draw

end ThreeCubesResearch.CubicBalance

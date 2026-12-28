import Dec28MarkedStart
import Dec27TransferPathNear

/-! Approximate the diagonal direction while preserving the modulus and prime exclusions. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {H : Eis} {R : ℤ}

theorem difference_eq (S : Eis) : ell (S*J 0 1)=3*difference S := by
  simp [ell,difference,J]
  ring

theorem small_angle (r : Range n P M) (hr : 1≤R) (a : Abundant n M H)
    (odd : ¬2∣difference H) (Q : ℕ) :
    ∃ S : Eis, Good n Q S.norm ∧ Rel M S H ∧ difference S≠0 ∧
      3*R^2*difference S^2≤S.norm := by
  obtain ⟨X,g,_,e⟩ := a Q
  obtain ⟨l,hl⟩ := exists_nat_gt (24*(8*R+1)*R)
  obtain ⟨F,p⟩ := paths r (show 1≤8*R+1 by omega) Q l
  let Y := X*J 0 1
  have nm (j : ℕ) : (F j*Y).norm=(F 0).norm*Y.norm := by rw [map_mul,p.norm]
  obtain ⟨j,_,h⟩ := path_near (F:=fun j => F j*Y) hr hl nm
    (fun j le => (p.edge j le).mul Y)
  have he : Rel M (F j*X) H := by simpa using (p.rel j).mul e
  refine ⟨F j*X,by rw [map_mul,p.norm]; exact p.good.mul g,he,?_,?_⟩
  · intro z
    have dm : (2:ℤ)∣(M:ℤ) := (r.primes Nat.prime_two).mpr (by have := r.seven;omega)
    exact odd (((he.1.sub he.2).of_dvd dm).dvd_iff.mp (by rw [←difference,z]; exact dvd_zero _))
  dsimp [Y] at h
  rw [←mul_assoc,difference_eq,map_mul,norm_J] at h
  rw [map_mul,p.norm]
  linarith only [h]

#print axioms small_angle

end ThreeCubesResearch.CubicBalance

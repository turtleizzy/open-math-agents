import Dec30NXAGapDouble

/-! The prescribed sum of one has rational points whose third coordinate has arbitrarily large denominators. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

variable {p n a b l r t : ℤ}

theorem Point.triple (s : Point p a b l) (f : 4*n=1-p^2) :
    ∃ x y z : ℚ, x^3+y^3+z^3=n ∧ x+y=1 ∧ 12*(l:ℚ)^2*z= -(a:ℚ) := by
  have h : (l:ℚ)≠0 := by exact_mod_cast s.den
  let X := (a:ℚ)/l^2
  let Y := (b:ℚ)/l^3
  have r : X^3-432*p^2=Y^2 := by
    dsimp [X,Y]
    field_simp
    exact_mod_cast (show a^3-l^6*432*p^2=b^2 by linear_combination s.eq)
  have e : 4*(n:ℚ)=1-(p:ℚ)^2 := by exact_mod_cast f
  refine ⟨(36+Y)/72,(36-Y)/72,-X/12,?_,by ring,?_⟩
  · linear_combination -r/1728-e/4
  unfold X
  field_simp

theorem denominator {z : ℚ} {k : ℕ} (u : ¬2∣a) (d : (2:ℤ)^k∣l)
    (w : 12*(l:ℚ)^2*z= -(a:ℚ)) : 2^k∣z.den := by
  have y : 12*l^2*z.num= -a*(z.den:ℤ) := by
    have e := congrArg (fun x : ℚ => x*z.den) w
    rw [mul_assoc _ z,Rat.mul_den_eq_num] at e
    exact_mod_cast e
  have v : (2:ℤ)^k∣(-a)*(z.den:ℤ) := by
    rw [←y]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow d (by decide)) _) _
  have e := ((Int.prime_two.coprime_iff_not_dvd.mpr u).neg_right.pow_left
    (m:=k)).dvd_of_dvd_mul_left v
  exact_mod_cast e

theorem tower (e : p=r*U r t) (o : ¬2∣p) (f : 4*n=1-p^2) (k : ℕ) :
    ∃ x y z : ℚ, x^3+y^3+z^3=n ∧ x+y=1 ∧ 2^k∣z.den := by
  obtain ⟨_,_,_,s,j⟩ := (initial e o).raise k
  obtain ⟨x,y,z,a,b,c⟩ := s.triple f
  exact ⟨x,y,z,a,b,denominator s.unit j c⟩

#print axioms tower

end AGap

end ThreeCubesResearch.NX

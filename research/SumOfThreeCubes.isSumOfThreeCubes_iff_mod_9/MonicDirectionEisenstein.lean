import LowDegreePolynomialObstruction
import FactorCertificate

/-! Integral roots for the monic three-cube pencil with fixed residual
quadratic field. The binary cubic primes theorem is external. -/

namespace ThreeCubesResearch.MonicDirectionEisenstein

variable {S : Type*} [CommRing S]

def P (t u : S) : S :=
  22976*t^3 + 4872*t^2*u + 3618*t*u^2 + 9*u^3

def x (t u : S) : S := 2*t-57*u
def y (t u : S) : S := 57*u-t
def z (t u : S) : S := 41*t+3*u
def b (t u : S) : S := -42*t-3*u
def c (t u : S) : S := 3*u-38*t
def q (t u : S) : S := 5052*t^2+396*t*u+27*u^2

def pencil (r v n T : S) : S := T^3-6*r*v*T+3*r*v*(r+v)-n

theorem sum_cubes (t u : S) : x t u^3 + y t u^3 + z t u^3 = 3*P t u := by
  unfold x y z P
  ring

/-- The original pencil uses the coordinate order x,z,y. -/
theorem split (t u s : S) :
    pencil (z t u+y t u) (x t u+y t u) (3*P t u) (x t u+y t u+z t u+s) =
      s*(s^2-3*b t u*s+q t u) := by
  unfold pencil x y z P b q
  ring

theorem quadratic_discriminant (t u : S) :
    (3*b t u)^2-4*q t u = -3*c t u^2 := by
  unfold b c q
  ring

theorem quadratic_positive (t u s : ℝ) (hc : c t u ≠ 0) :
    0 < s^2-3*b t u*s+q t u := by
  nlinarith [quadratic_discriminant t u, sq_nonneg (2*s-3*b t u), sq_pos_of_ne_zero hc]

theorem positive_seed :
    (x (29:ℤ) 1, y (29:ℤ) 1, z (29:ℤ) 1, c (29:ℤ) 1) =
      (1, 28, 1192, - (1099 : ℤ)) := by
  norm_num [x,y,z,c]

private def coefficients : Fin 4 → ℤ := ![22976, 4872, 3618, 9]

set_option maxRecDepth 10000 in
private theorem no_mod_thirteen : ∀ u v : ZMod 13, (u ≠ 0 ∨ v ≠ 0) →
    (∑ i : Fin 4, (coefficients i : ZMod 13)*u^(3-i.val)*v^i.val) ≠ 0 := by
  decide

theorem no_rational_root (t : ℚ) : P t 1 ≠ 0 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := LowDegreePolynomialObstruction.no_rat_root_of_mod_prime
    (p := 13) coefficients no_mod_thirteen t
  intro ht
  apply h
  simp only [coefficients, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ]
  norm_num
  unfold P at ht
  linear_combination ht

theorem hessian_bezout :
    let A : ℤ := 22976
    let B : ℤ := 4872
    let C : ℤ := 3618
    let D : ℤ := 9
    133077212*(B^2-3*A*C)+1904638350*(B*C-9*A*D)-(C^2-3*B*D)=180 := by
  norm_num

def lifted (t u : S) : S := 1624*t^2*u+1206*t*u^2+3*u^3

theorem three_lift (t u : S) : P t u=22976*t^3+3*lifted t u := by
  unfold P lifted
  ring

theorem lifted_mod_three (t u : ZMod 3) : lifted t u=t^2*u := by decide +revert

theorem minors :
    ((2:ℤ)*57-(-57)*(-1),(2:ℤ)*3-(-57)*41,(-1:ℤ)*3-57*41) =
      (3*19,3*11*71,-4*9*5*13) := by norm_num

def good {p : ℕ} (t u : ZMod p) : Prop :=
  (x t u ≠ 0 ∨ y t u ≠ 0) ∧ (x t u ≠ 0 ∨ z t u ≠ 0) ∧ (y t u ≠ 0 ∨ z t u ≠ 0)

instance (p : ℕ) [NeZero p] (t u : ZMod p) : Decidable (good t u) := by
  unfold good
  infer_instance

def scales (p : ℕ) [NeZero p] (data : List (ZMod p × ZMod p)) : Prop :=
  ∀ r : ZMod p, r ≠ 0 → ∃ a ∈ data, ∃ k : ZMod p, P (k*a.1) (k*a.2)=r ∧ good (k*a.1) (k*a.2)

instance (p : ℕ) [NeZero p] (data : List (ZMod p × ZMod p)) : Decidable (scales p data) := by
  unfold scales
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem small_unit_lifts :
    scales 2 [(0,1)] ∧ scales 3 [(1,0)] ∧ scales 5 [(0,1)] ∧
    scales 7 [(0,1),(1,1),(1,6)] ∧ scales 11 [(0,1)] ∧
    scales 13 [(0,1),(1,0),(1,1)] ∧ scales 19 [(1,0),(1,1),(1,7)] ∧ scales 71 [(0,1)] := by
  decide

theorem positive_examples :
    (x (100:ℤ) 3,y (100:ℤ) 3,z (100:ℤ) 3,P (100:ℤ) 3) =
      (29,71,4109,(23125416443:ℤ)) ∧
    (x (104:ℤ) 3,y (104:ℤ) 3,z (104:ℤ) 3,P (104:ℤ) 3) =
      (37,67,4273,(26006348611:ℤ)) := by
  norm_num [x,y,z,P]

/-- One elementary slice with the first coordinate fixed in advance. -/
theorem prescribed_slice (C k : S) :
    let a := 29*C+57*k
    let d := C+2*k
    x a d=C ∧ y a d=28*C+57*k ∧ z a d=1192*C+2343*k ∧
      c a d= -1099*C-2160*k := by
  unfold x y z c
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem prescribed_congruence (C k : ℤ) :
    9 ∣ C^3+(28*C+57*k)^3+(1192*C+2343*k)^3-3*C^3 := by
  use 188187982*C^3+1109709680*C^2*k+2181250860*C*k^2+1429159200*k^3
  ring

theorem prescribed_positive (C k : ℤ) (hC : 0<C) (hk : 0≤k) :
    0<28*C+57*k ∧ 0<1192*C+2343*k ∧ -1099*C-2160*k≠0 := by omega

#print axioms prescribed_slice
#print axioms prescribed_congruence
#print axioms prescribed_positive

namespace Ruling

def L (j : S) : S := 12*j+7
def X1 (j : S) : S := -648*j^2-864*j-288
def X2 (j : S) : S := -18*j-13
def Y1 (j : S) : S := 648*j^2+900*j+309
def Y2 (j : S) : S := 18*j+14
def Z1 (j : S) : S := -432*j^2-612*j-213
def Z2 (j : S) : S := -12*j-10

theorem determinants (j : S) :
    2*(X1 j*Y2 j-X2 j*Y1 j)= -3*(L j+3) ∧
    2*(X1 j*Z2 j-X2 j*Z1 j)= 3*(L j^2+3*L j+4) ∧
    2*(Y1 j*Z2 j-Y2 j*Z1 j)= -3*(L j+1)*(L j+2) := by
  unfold X1 Y1 Z1 X2 Y2 Z2 L
  exact ⟨by ring, by ring, by ring⟩

theorem first_coordinate (j k C : S) :
    let t := C*(9*j+6)-k*X2 j
    let u := C*(-(18*j+13)^2+3*(18*j+13)-3)+k*X1 j
    X1 j*t+X2 j*u = C := by
  unfold X1 X2
  dsimp
  ring

theorem half_midpoint (j t u : S) :
    let l := L j
    let W1 := u
    let W2 := u+6*l*t
    let W3 := l*u+3*(l^2+1)*t
    let B := W1+W2+W3
    W1^2-W2^2+W3^2 = (l*u+3*(l^2-1)*t)^2 ∧
    2*(X1 j*t+X2 j*u)=W1-3*B ∧
    2*(Y1 j*t+Y2 j*u)=W2+3*B ∧
    2*(Z1 j*t+Z2 j*u)=W3-3*B := by
  unfold X1 Y1 Z1 X2 Y2 Z2 L
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

end Ruling

#print axioms Ruling.determinants
#print axioms Ruling.first_coordinate
#print axioms Ruling.half_midpoint

section Lucas
set_option maxRecDepth 10000

private theorem prime_17707057 : Nat.Prime 17707057 := by
  apply FactorCertificate.prime_of_certificate 17707057 5 [(2,4), (3,1), (23,1), (43,1), (373,1)]
  · exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩
  all_goals decide +kernel

private theorem prime_23125416443 : Nat.Prime 23125416443 := by
  apply FactorCertificate.prime_of_certificate 23125416443 2 [(2,1), (653,1), (17707057,1)]
  · exact ⟨(by decide +kernel), (by decide +kernel), prime_17707057, trivial⟩
  all_goals decide +kernel

private theorem prime_1709 : Nat.Prime 1709 := by
  apply FactorCertificate.prime_of_certificate 1709 3 [(2,2), (7,1), (61,1)]
  · exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), trivial⟩
  all_goals decide +kernel

private theorem prime_26006348611 : Nat.Prime 26006348611 := by
  apply FactorCertificate.prime_of_certificate 26006348611 3 [(2,1), (3,2), (5,1), (11,1), (19,1), (809,1), (1709,1)]
  · exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), prime_1709, trivial⟩
  all_goals decide +kernel

end Lucas

theorem example_primes : Nat.Prime 23125416443 ∧ Nat.Prime 26006348611 :=
  ⟨prime_23125416443, prime_26006348611⟩

#print axioms example_primes
#print axioms split
#print axioms sum_cubes
#print axioms quadratic_positive
#print axioms positive_seed
#print axioms no_rational_root
#print axioms hessian_bezout
#print axioms three_lift
#print axioms lifted_mod_three
#print axioms minors
#print axioms small_unit_lifts
#print axioms positive_examples

end ThreeCubesResearch.MonicDirectionEisenstein

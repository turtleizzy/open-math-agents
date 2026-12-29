import Dec29ICNPure
import Dec29ICNComposition

/-! Integral recurrences for both legs and covariance under multiplication by ρ. -/
namespace ThreeCubesResearch.ICN.Tensor.Pure
open Matrix
variable {R : Type*} [CommRing R]

def pair (p v : V R) (j : ℕ) : V R := P (E^[j] p) *ᵥ D^[j] v

theorem pair_shift (p v : V R) (j : ℕ) :
    pair p v (j+1) = pair (E p) (D v) j := by
  rw [pair, pair, Function.iterate_succ_apply, Function.iterate_succ_apply]

theorem pair_total (p v : V R) (j : ℕ) : h (pair p v j) = h (P p *ᵥ v) := by
  induction j generalizing p v with
  | zero => rfl
  | succ j ih => rw [pair_shift,ih,paired]

private theorem pair_step (p v : V R) :
    pair p v 3 =
      (-24:R) • pair p v 2 + (27:R) • rot (rot (pair p v 2)) +
      (24:R) • pair p v 1 - (27:R) • rot (pair p v 1) + pair p v 0 := by
  ext i
  simp only [pair, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    rot, Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;>
    simp [Function.iterate_succ_apply, P,E,D] <;> ring

theorem pair_rec (p v : V R) (j : ℕ) :
    pair p v (j+3) =
      (-24:R) • pair p v (j+2) + (27:R) • rot (rot (pair p v (j+2))) +
      (24:R) • pair p v (j+1) - (27:R) • rot (pair p v (j+1)) + pair p v j := by
  induction j generalizing p v with
  | zero => exact pair_step _ _
  | succ j ih =>
    rw [pair_shift p v (j+3), pair_shift p v (j+2), pair_shift p v (j+1),
      pair_shift p v j, ih]

theorem f_rec (v : V R) :
    f (E (E (E v))) - 3*f (E (E v)) + 1947*f (E v) - f v = -432*nm (alpha v) := by
  simp [f,E,nm,alpha]
  ring

theorem rot_cross (p q : V R) : rot p ⨯₃ rot q = rot (p ⨯₃ q) := by
  ext i
  fin_cases i <;> simp [rot,cross_apply]

theorem rot_F (v : V R) : F (rot v) = F v := by simp [rot,F]; ring

theorem H_S (p q v : V R) : H (S p) (S q) v = rot (H p q (S v)) := by
  rw [H,H,P_S,P_S,rot_cross]

theorem G_S [IsDomain R] (p q v : V R) (h : f v ≠ 0) :
    G (S p) (S q) v = 3*G p q (S v) := by
  have h₁ := compose (S p) (S q) v
  rw [H_S,rot_F,compose,f_S] at h₁
  apply mul_left_cancel₀ h
  linear_combination h₁

def dual (t : V R) : V R := ![t 2,-3*t 0,-3*t 1]
def pull (t : V R) : V R := ![3*t 0*t 1+t 2^2,-3*t 0^2-t 1*t 2,-t 0*t 2+t 1^2]
def dualNorm (t : V R) := nm ![t 2,-t 1,t 0]

theorem cross_S (p q : V R) : S p ⨯₃ S q = dual (p ⨯₃ q) := by
  ext i
  fin_cases i <;> simp [S,cross_apply,dual] <;> ring

theorem pull_cross (t : V R) :
    pull t ⨯₃ S (pull t) = (-dualNorm t) • t := by
  ext i
  fin_cases i <;> simp [S,cross_apply,pull,dualNorm,nm] <;> ring

theorem H_pull (p q v : V R) :
    let u := pull (p ⨯₃ q)
    H u (S u) v = (-dualNorm (p ⨯₃ q)) • H p q v := by
  dsimp only
  rw [H_eq,H_eq,pull_cross,mulVec_smul]

#print axioms pair_total
#print axioms pair_rec
#print axioms f_rec
#print axioms H_S
#print axioms G_S
#print axioms cross_S
#print axioms pull_cross
#print axioms H_pull
end ThreeCubesResearch.ICN.Tensor.Pure

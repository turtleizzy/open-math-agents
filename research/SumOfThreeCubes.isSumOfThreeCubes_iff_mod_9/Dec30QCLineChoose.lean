import Dec30QCLineMoment

/-! Binomial recurrences in three windows of the same polynomial product. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {p m : ℕ} [Fact p.Prime]

def low (p m j : ℕ) := ((2*m).choose j : ZMod p)
def mid (m : ℕ) (v : ZMod p) (j : ℕ) := v * m.choose j
def high (m : ℕ) (u : ZMod p) (j : ℕ) := u * (2*m).choose (m+j)

theorem step (p : ℕ) {n j : ℕ} (hj : j ≤ n) :
    (j+1:ZMod p) * n.choose (j+1) = (n-j:ZMod p)*n.choose j := by
  have eq := congrArg (Nat.cast (R:=ZMod p)) (Nat.choose_succ_right_eq n j)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hj] at eq
  linear_combination eq

theorem char (h : p-1=3*m) : 3*(m : ZMod p)+1=0 := by
  have h0 : 3*m+1=p := by have := (Fact.out : p.Prime).pos; omega
  have e := congrArg (Nat.cast (R:=ZMod p)) h0
  rw [ZMod.natCast_self] at e
  push_cast at e
  exact e

theorem low_eq (h : p-1=3*m) (hm : 7≤m) (j : ℕ) (hj : j≤5) :
    3*(j+1:ZMod p)*low p m (j+1)+(3*j+2)*low p m j=0 := by
  have e := step p (show j ≤ 2*m by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  unfold low
  linear_combination 3*e + 2*((2*m).choose j : ZMod p)*char h

theorem mid_eq (h : p-1=3*m) (hm : 7≤m) (v : ZMod p) (j : ℕ) (hj : j≤5) :
    3*(j+1:ZMod p)*mid m v (j+1)+(3*j+1)*mid m v j=0 := by
  have e := step p (show j ≤ m by omega)
  unfold mid
  linear_combination 3*v*e + v*m.choose j*char h

theorem high_eq (h : p-1=3*m) (hm : 7≤m) (u : ZMod p) (j : ℕ) (hj : j≤5) :
    (3*j+2:ZMod p)*high m u (j+1)+(3*j+1)*high m u j=0 := by
  have e := step p (show m+j ≤ 2*m by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,add_assoc m j 1] at e
  unfold high
  linear_combination 3*u*e +
    u*(((2*m).choose (m+j):ZMod p) - (2*m).choose (m+(j+1)))*char h

#print axioms low_eq
#print axioms mid_eq
#print axioms high_eq

end Line

end ThreeCubesResearch.QC

import Dec30SCritPrice

/-! Explicit prime-block dimensions for the dyadic tail. -/
namespace ThreeCubesResearch.SCrit.Dyadic
open _root_.ThreeCubesResearch.SCrit.Count

def dim (n : ℕ) : ℕ := 2^(n^2)
def low (n : ℕ) : ℕ := 2^(n^2-3)
def supply (n : ℕ) : ℕ := 2^(4*n)
def target (n : ℕ) : ℕ := n^4-12*n^3
def threshold (n : ℕ) : ℤ := 2^(n^4)
def del (n : ℕ) : ℕ := n^2-2*n
def weak (n : ℕ) : ℕ := 4*n^6
def strong (n : ℕ) : ℕ := n^6+1

variable {n : ℕ}

theorem square_cost (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

theorem sixth_cost (h : 16 ≤ n) : n^6 ≤ 2^(3*n) := by
  rw [show (3:ℕ)*n = n*3 by ring,pow_mul,show n^6 = (n^2)^3 by ring]
  exact Nat.pow_le_pow_left (square_cost (by omega)) 3

theorem dim_low (h : 16 ≤ n) : dim n = 8*low n := by
  unfold dim low
  rw [mul_comm,show (8:ℕ)=2^3 by decide,Nat.pow_sub_mul_pow _ (by nlinarith)]

theorem weak_low (h : 16 ≤ n) : 2*weak n ≤ low n := by
  unfold low weak
  have k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 3*n+3 ≤ n^2-3 by apply Nat.le_sub_of_add_le; nlinarith)
  rw [pow_add] at k
  linarith [sixth_cost h]

theorem strong_supply (h : 16 ≤ n) : 2*strong n ≤ supply n := by
  unfold supply strong
  have k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3*n+2 ≤ 4*n by omega)
  rw [pow_add] at k
  linarith [sixth_cost h,Nat.two_pow_pos (3*n)]

theorem del_weak (n : ℕ) : del n ≤ weak n := by
  unfold del weak
  have e := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (n^2)
  rw [← pow_mul] at e
  norm_num at e
  omega

theorem del_supply (h : 16 ≤ n) : del n ≤ supply n :=
  (Nat.sub_le _ _).trans ((square_cost (by omega : 4 ≤ n)).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))

def sizes (n : ℕ) (h : 16 ≤ n) : Sizes :=
  ⟨low n, supply n, weak n, strong n, del n, by have := weak_low h; omega,
    by have := strong_supply h; omega,by have := weak_low h; have := del_weak n; omega⟩

theorem light_exponent (h : 16 ≤ n) : target n + 3 ≤ low n := by
  have e : n^4 ≤ n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have k := weak_low h
  unfold weak at k
  unfold target
  have y : 0 < n^6 := by positivity
  omega

theorem weak_exponent (h : 16 ≤ n) :
    target n + 3 + 4 * weak n ≤ target (n^2) := by
  unfold target weak
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

theorem strong_exponent (h : 16 ≤ n) :
    target n + 3 + (n^2+1-4*n)*strong n ≤ target (n^2) := by
  unfold target strong
  rw [Nat.sub_mul]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

theorem reverse_exponent (h : 16 ≤ n) :
    target n + 3 ≤ (n^2-4*n-5)*del n := by
  unfold target del
  simp only [Nat.sub_mul,Nat.mul_sub]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

#print axioms sizes
#print axioms weak_exponent
#print axioms strong_exponent
#print axioms reverse_exponent

end ThreeCubesResearch.SCrit.Dyadic

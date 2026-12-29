import Dec29ICNGraphMatrix

/-! Homogeneous interpolation of the scalar lift. -/
namespace ThreeCubesResearch.ICN.Graph

open Matrix Finset

variable {ι : Type}

def block (d : ℕ) (x y G : ι → ℤ) : Matrix ι (Fin (d+1)) ℤ :=
  Matrix.of fun i j => G i*(x i)^(d-j.val)*(y i)^j.val

def shift (d : ℕ) (a b : ℤ) : Matrix (Fin (d+2)) (Fin (d+1)) ℤ :=
  Matrix.of fun i j => (if i=j.castSucc then a else 0) + (if i=j.succ then b else 0)

theorem block_bound (d : ℕ) {x y G : ι → ℤ} {A R : ℤ}
    (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) (hg : ∀ i, |G i| ≤ A)
    (i : ι) (j : Fin (d+1)) : |block d x y G i j| ≤ A*R^d := by
  simp only [block,Matrix.of_apply,abs_mul,abs_pow]
  have p := pow_le_pow_left₀ (abs_nonneg _) (hx i) (d-j.val)
  have q := pow_le_pow_left₀ (abs_nonneg _) (hy i) j.val
  have r := mul_le_mul (hg i) p (by positivity) ha
  refine (mul_le_mul r q (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : j.val ≤ d)]

theorem shift_mul (d : ℕ) (x y G : ι → ℤ) (a b : ℤ) (i : ι) (j : Fin (d+1)) :
    (block (d+1) x y G * shift d a b) i j =
      (a*x i+b*y i)*block d x y G i j := by
  rw [Matrix.mul_apply]
  simp only [shift,Matrix.of_apply,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [block,Matrix.of_apply,Fin.val_castSucc,Fin.val_succ]
  rw [show d+1-j.val=d-j.val+1 by omega,
    show d+1-(j.val+1)=d-j.val by omega,pow_succ,pow_succ]
  ring

theorem congr_block (d : ℕ) {B a b : ℤ} (x y G k : ι → ℤ)
    (hit : ∀ i, B ∣ k i-(a*x i+b*y i)*G i) :
    ∃ W, block d x y k = block (d+1) x y G * shift d a b+B•W := by
  choose t ht using hit
  refine ⟨block d x y t,?_⟩
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,shift_mul]
  simp only [block,Matrix.of_apply]
  rw [sub_eq_iff_eq_add.mp (ht i)]
  ring

abbrev Ix (d : ℕ) := Fin (d+2) ⊕ Fin (d+1)

theorem graph_vanish (d : ℕ) {x y G k : Ix d → ℤ} {B a b R A C : ℤ}
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R)
    (hg : ∀ i, |G i| ≤ A) (hk : ∀ i, |k i| ≤ C)
    (hit : ∀ i, B ∣ k i-(a*x i+b*y i)*G i)
    (fit : Fintype.card (Equiv.Perm (Ix d)) *
      ((A*R^(d+1))^(d+2) * (C*R^d)^(d+1)) < B^(d+1)) :
    ((block (d+1) x y G).fromCols (block d x y k)).det = 0 := by
  obtain ⟨W,hW⟩ := congr_block d x y G k hit
  exact vanish (by positivity : 0 ≤ A*R^(d+1)) (by positivity : 0 ≤ C*R^d)
    (block_bound _ ha hr hx hy hg) (block_bound _ hc hr hx hy hk)
    _ W hW (by simpa only [Fintype.card_fin] using fit)

#print axioms congr_block
#print axioms graph_vanish

end ThreeCubesResearch.ICN.Graph

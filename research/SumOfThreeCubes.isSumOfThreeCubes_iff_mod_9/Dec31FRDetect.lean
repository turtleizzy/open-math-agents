import Dec31FRWhole
import Dec29FXMeshRadical

/-! Polynomial size estimates for recovering a rational point from finitely
many proportionality conditions on its gradient. -/
namespace ThreeCubesResearch.FR

open Stride XS MeshSharp
set_option maxHeartbeats 900000

def Cost (B : ℤ) (k : ℕ) (x : ℤ) : Prop := |x| ≤ B^k

variable {M k l : ℕ} {x y B n D a b c : ℤ}

theorem single (h : |x| ≤ B) : Cost B 1 x := by simpa [Cost] using h

theorem Cost.raise (h : Cost B k x) (hB : 2 ≤ B) (e : k ≤ l) :
    Cost B l x := le_trans h (pow_le_pow_right₀ (show 1 ≤ B by omega) e)

theorem Cost.mul (h : Cost B k x) (g : Cost B l y) : Cost B (k+l) (x*y) := by
  unfold Cost at *
  rw [abs_mul, pow_add]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

theorem Cost.pow (h : Cost B k x) (j : ℕ) : Cost B (k*j) (x^j) := by
  unfold Cost at *
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem Cost.plus (h : Cost B k x) (g : Cost B l y) (hB : 2 ≤ B) :
    Cost B (max k l + 1) (x+y) := by
  apply (abs_add_le x y).trans
  apply (add_le_add (h.raise hB (le_max_left k l)) (g.raise hB (le_max_right k l))).trans
  rw [pow_succ]
  have t : 0 ≤ B ^ max k l := pow_nonneg (by omega) _
  linarith only [mul_le_mul_of_nonneg_left hB t]

theorem Cost.minus (h : Cost B k x) (g : Cost B l y) (hB : 2 ≤ B) :
    Cost B (max k l + 1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.plus (show Cost B l (-y) by simpa [Cost] using g) hB

def cap (M : ℕ) := (M:ℤ)^20

theorem Frame.cap_big (f : Frame M) : 16 ≤ cap M := by
  have k : 16 ≤ (M:ℤ) := by exact_mod_cast f.big
  exact k.trans (le_self_pow₀ (by omega) (by decide : 20 ≠ (0:ℕ)))

theorem Frame.cap_force (f : Frame M)
    (r : ∀ p : ℕ, p.Prime → p ≤ M → (high M p:ℤ) ∣ x)
    (h : Cost (cap M) k x) (l : k ≤ 100) : x = 0 := by
  apply f.force r
  have t := h.raise (by have := f.cap_big; omega) l
  simpa [Cost,cap,← pow_mul] using t

theorem sizes (h : 16 ≤ B)
    (nf : Cost B 1 n) (df : Cost B 1 D)
    (af : Cost B 1 a) (bf : Cost B 1 b) (cf : Cost B 1 c) :
    Cost B 16 (2*(n^2*D^3-b^3)*(n^2*D^3-c^3)) ∧
    Cost B 20 (4*n*D^2*a*splitFactor n D a b c) ∧
    Cost B 20 (splitValue n D a b c) := by
  have hB : 2 ≤ B := by omega
  have two : Cost B 1 2 := single (by norm_num; omega)
  have four : Cost B 1 4 := single (by norm_num; omega)
  have eight : Cost B 1 8 := single (by norm_num; omega)
  have u := (nf.pow 2).mul (df.pow 3)
  have p := (((u.minus (af.pow 3) hB).minus (bf.pow 3) hB).minus (cf.pow 3) hB)
  have v := (two.mul (af.pow 3)).plus p hB
  have w := ((((eight.mul (nf.pow 2)).mul (df.pow 3)).mul (af.pow 3)).plus (p.pow 2) hB)
  have t := (((af.pow 3).mul (bf.pow 3)).plus ((bf.pow 3).mul (cf.pow 3)) hB).plus
    ((cf.pow 3).mul (af.pow 3)) hB
  exact ⟨((two.mul (u.minus (bf.pow 3) hB)).mul (u.minus (cf.pow 3) hB)).raise hB (by decide),
      ((((four.mul nf).mul (df.pow 2)).mul af).mul v).raise hB (by decide),
      (w.minus (four.mul t) hB).raise hB (by decide)⟩

#print axioms Frame.cap_force
#print axioms sizes

end ThreeCubesResearch.FR

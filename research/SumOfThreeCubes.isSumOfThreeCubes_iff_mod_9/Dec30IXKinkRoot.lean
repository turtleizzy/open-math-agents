import Mathlib

/-! An explicit archimedean bound for two quadratic forms at one real direction. -/
namespace ThreeCubesResearch.IX.Kink

noncomputable section

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ

def Quad.eval (P : Quad) (x y : ℝ) := P.a*x^2+P.b*x*y+P.c*y^2
def Quad.rev (P : Quad) : Quad := ⟨P.c,P.b,P.a⟩
def Quad.size (P : Quad) (H : ℝ) : Prop := |P.a| ≤ H ∧ |P.b| ≤ H ∧ |P.c| ≤ H

variable (P Q : Quad) (x y : ℝ)
def mid := P.a*Q.c-P.c*Q.a
def fst := P.a*Q.b-P.b*Q.a
def lst := P.b*Q.c-P.c*Q.b
def res := mid P Q ^ 2 - fst P Q * lst P Q

theorem eval_rev : P.rev.eval y x = P.eval x y := by
  simp only [Quad.rev,Quad.eval]
  ring

theorem res_rev : res P.rev Q.rev = res P Q := by
  simp only [Quad.rev,res,mid,fst,lst]
  ring

theorem res_identity :
    res P Q*x^3 =
      (mid P Q*x-lst P Q*y)*(Q.c*P.eval x y-P.c*Q.eval x y) -
      (lst P Q*x)*(Q.b*P.eval x y-P.b*Q.eval x y) := by
  simp only [res,mid,fst,lst,Quad.eval]
  ring

theorem two_terms {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) : |a*b-c*d| ≤ A*B+C*D := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc))

variable {P Q x y}
theorem res_bound_fst {H δ : ℝ} (hp : P.size H) (hq : Q.size H)
    (hx : |x| = 1) (hy : |y| ≤ 1) (ha : |P.eval x y| ≤ δ) (hb : |Q.eval x y| ≤ δ) :
    |res P Q| ≤ 12*H^3*δ := by
  have hm : |mid P Q| ≤ H*H+H*H := two_terms hp.1 hq.2.2 hp.2.2 hq.1
  have hn : |lst P Q| ≤ H*H+H*H := two_terms hp.2.1 hq.2.2 hp.2.2 hq.2.1
  have hm' := two_terms hm hx.le hn hy
  have hn' : |lst P Q*x| ≤ H*H+H*H := by rw [abs_mul,hx,mul_one]; exact hn
  have h := two_terms hm' (two_terms hq.2.2 ha hp.2.2 hb) hn'
    (two_terms hq.2.1 ha hp.2.1 hb)
  rw [← res_identity,abs_mul,abs_pow,hx,one_pow,mul_one] at h
  exact h.trans_eq (by ring)

theorem res_bound {H δ : ℝ} (hp : P.size H) (hq : Q.size H)
    (hxy : max |x| |y| = 1) (ha : |P.eval x y| ≤ δ) (hb : |Q.eval x y| ≤ δ) :
    |res P Q| ≤ 12*H^3*δ := by
  rcases max_choice |x| |y| with h|h
  · exact res_bound_fst hp hq (h.symm.trans hxy) ((le_max_right _ _).trans_eq hxy) ha hb
  · rw [← res_rev]
    exact res_bound_fst (P := P.rev) (Q := Q.rev) ⟨hp.2.2,hp.2.1,hp.1⟩
      ⟨hq.2.2,hq.2.1,hq.1⟩ (h.symm.trans hxy) ((le_max_left _ _).trans_eq hxy)
      (by rw [eval_rev]; exact ha) (by rw [eval_rev]; exact hb)

theorem close_impossible {H δ : ℝ} (hp : P.size H) (hq : Q.size H)
    (hxy : max |x| |y| = 1) (ha : |P.eval x y| ≤ δ) (hb : |Q.eval x y| ≤ δ)
    (hn : 1 ≤ |res P Q|) (hs : 12*H^3*δ < 1) : False :=
  hs.not_ge (hn.trans (res_bound hp hq hxy ha hb))

end

#print axioms res_identity
#print axioms res_bound
#print axioms close_impossible

end ThreeCubesResearch.IX.Kink

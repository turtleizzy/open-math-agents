import Chart29Content
import Mathlib.Tactic.NormNum

/-! Fixed chord matrices on the P29 cubic. The identity in `strip` extracts
the exact scalar power responsible for shrinking primitive parameter vectors. -/
namespace ThreeCubesResearch.FourCenterDynamics

abbrev Vec := ℤ × ℤ

def scale (q : ℤ) (w : Vec) : Vec := (q*w.1,q*w.2)
def G (w : Vec) : Vec := (21640*w.1-27023*w.2,23253*w.1-21638*w.2)
def H (w : Vec) : Vec := (-21638*w.1+27023*w.2,-23253*w.1+21640*w.2)
def J (w : Vec) : Vec := (23905453*w.1+6592420*w.2,43957878*w.1-23905453*w.2)
def ell : ℤ := 160119499
def delta : ℤ := 861259477219969
def normForm (w : Vec) : ℤ := 23253*w.1^2-43278*w.1*w.2+27023*w.2^2

theorem GH (w : Vec) : G (H w)=scale ell w := by
  ext <;> simp [G,H,scale,ell] <;> ring

theorem HG (w : Vec) : H (G w)=scale ell w := by
  ext <;> simp [G,H,scale,ell] <;> ring

theorem JG (w : Vec) : J (G w)=H (J w) := by
  ext <;> simp [G,H,J] <;> ring

theorem JH (w : Vec) : J (H w)=G (J w) := by
  ext <;> simp [G,H,J] <;> ring

theorem norms (w : Vec) :
    normForm (G w)=ell*normForm w ∧ normForm (H w)=ell*normForm w ∧
    normForm (J w)=delta*normForm w := by
  constructor
  · unfold G normForm ell
    ring
  constructor
  · unfold H normForm ell
    ring
  · unfold J normForm delta
    ring

private theorem scale_mul (a b : ℤ) (w : Vec) : scale a (scale b w)=scale (a*b) w := by
  ext <;> simp [scale,mul_assoc]

private theorem G_scale (a : ℤ) (w : Vec) : G (scale a w)=scale a (G w) := by
  ext <;> simp [G,scale] <;> ring

private theorem H_scale (a : ℤ) (w : Vec) : H (scale a w)=scale a (H w) := by
  ext <;> simp [H,scale] <;> ring

/-- All conjugated powers interchange and scalar cancellation persists for arbitrary depth. -/
theorem strip (j r : ℕ) (w : Vec) :
    G^[j] (J (G^[j+r] w))=scale (ell^j) (H^[r] (J w)) ∧
    H^[j] (J (H^[j+r] w))=scale (ell^j) (G^[r] (J w)) := by
  have inter (s : ℕ) : J (G^[s] w)=H^[s] (J w) ∧ J (H^[s] w)=G^[s] (J w) := by
    induction s with
    | zero => exact ⟨rfl,rfl⟩
    | succ s ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨(JG _).trans (congrArg H ih.1),(JH _).trans (congrArg G ih.2)⟩
  have cancel (s : ℕ) (v : Vec) :
      G^[s] (H^[s] v)=scale (ell^s) v ∧ H^[s] (G^[s] v)=scale (ell^s) v := by
    induction s generalizing v with
    | zero => simp [scale]
    | succ s ih =>
      constructor
      · rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
        rw [(ih (H v)).1,G_scale,GH,scale_mul,pow_succ]
      · rw [Function.iterate_succ_apply',Function.iterate_succ_apply]
        rw [(ih (G v)).2,H_scale,HG,scale_mul,pow_succ]
  rw [(inter (j+r)).1,(inter (j+r)).2,Function.iterate_add_apply,Function.iterate_add_apply]
  exact ⟨(cancel j _).1,(cancel j _).2⟩

theorem quarter_bound :
    16*(2000*Chart29Content.K*1000)^2*delta^3 < ell^12 := by
  norm_num [Chart29Content.K,delta,ell]

#print axioms strip
#print axioms norms
#print axioms quarter_bound
end ThreeCubesResearch.FourCenterDynamics

import Dec29ICNRays

/-! At each residue degree we get all three leading powers by
interleaving the two cones. -/
namespace ThreeCubesResearch.ICN.Part

structure Catalog (P : ℤ → ℤ → ℝ → Prop) : Prop where
  unit : P 0 0 0
  join : ∀ {d e u f g v}, P d e u → P f g v → P (d+f) (e+g) (u+v)
  L : ∀ j, P (left j).2 ((left j).2-(left j).1) ((3-rho)*(left j).1-(left j).2)
  R : ∀ j, P (right j).2 ((right j).2+(right j).1) (rho*(right j).1-(right j).2)

namespace Catalog
variable {P : ℤ → ℤ → ℝ → Prop}

theorem copies (u : Catalog P) {d e : ℤ} {v : ℝ} (p : P d e v) (k : ℕ) :
    P (k*d) (k*e) (k*v) := by
  induction k with
  | zero => simpa using u.unit
  | succ k ih =>
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using u.join ih p

theorem on_left (u : Catalog P) {a b : ℤ} (t : Comb left a b) :
    P b (b-a) ((3-rho)*a-b) := by
  obtain ⟨j,k,l,rfl,rfl⟩ := t
  convert u.join (u.copies (u.L j) k) (u.copies (u.L (j+1)) l) using 1 <;>
    push_cast <;> ring

theorem on_right (u : Catalog P) {a b : ℤ} (t : Comb right a b) :
    P b (b+a) (rho*a-b) := by
  obtain ⟨j,k,l,rfl,rfl⟩ := t
  convert u.join (u.copies (u.R j) k) (u.copies (u.R (j+1)) l) using 1 <;>
    push_cast <;> ring

theorem lower (u : Catalog P) {d l : ℤ} (hd : 0≤d)
    (h₁ : rho*d < l) (h₂ : (l:ℝ) < rho*(d+1)) :
    ∃ w : ℝ, w < 1 ∧ P d (d-l) w := by
  have h : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hp := (mul_nonneg rho_pos.le h).trans_lt h₁
  have hl : 0 < l := by exact_mod_cast hp
  refine ⟨_,?_,u.on_left (left_cover _ _ hl hd h₁)⟩
  have g := mul_lt_mul_of_pos_left h₂ (sub_pos.mpr rho_bounds.2)
  have t := congrArg (fun x => x*((d:ℝ)+1)) rho_eq
  linarith

theorem upper (u : Catalog P) {d f : ℤ} (hd : 0<d)
    (h₁ : (f:ℝ) < rho*d) (h₂ : rho*(d+1) < (f:ℝ)+3) :
    ∃ w : ℝ, w < 1 ∧ P d (d+(3*d-f)) w := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have g := mul_lt_mul_of_pos_right rho_bounds.2 dp
  have t : f < 3*d := by exact_mod_cast h₁.trans g
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
  have v := mul_le_mul_of_nonneg_right rho_bounds.1 dp.le
  have s : 2*d ≤ f := by
    have : 2*(d:ℝ) ≤ f := by linarith [rho_bounds.1]
    exact_mod_cast this
  have e : (d:ℝ)<rho*((3*d-f:ℤ):ℝ) := by
    push_cast
    linarith [mul_lt_mul_of_pos_left h₁ rho_pos,congrArg (fun x => x*(d:ℝ)) rho_eq]
  refine ⟨_,?_,u.on_right (right_cover _ _ (by omega) (by omega) e)⟩
  push_cast
  linarith [mul_lt_mul_of_pos_left h₂ rho_pos,
    congrArg (fun x => x*(d:ℝ)) rho_eq,rho_eq]

theorem no_eq {d f : ℤ} (hd : 0<d) : rho*d ≠ (f:ℝ) := by
  intro e
  exact rho_irr.ne_rational f d
    ((eq_div_iff (show (d:ℝ)≠0 by exact_mod_cast hd.ne')).mpr e)

theorem every (u : Catalog P) (d e : ℤ) (hd : 0≤d) :
    ∃ (a : ℤ) (w : ℝ), a%3=e%3 ∧ w < 1 ∧ P d a w := by
  let f : ℤ := ⌊rho*(d:ℝ)⌋
  have h := Int.floor_le (rho*(d:ℝ))
  have t := Int.lt_floor_add_one (rho*(d:ℝ))
  change (f:ℝ) ≤ rho*d at h
  change rho*(d:ℝ)<(f:ℝ)+1 at t
  by_cases e1 : (d-(f+1))%3=e%3
  · obtain ⟨w,hw,p⟩ := u.lower (l:=f+1) hd (by push_cast;linarith)
      (by push_cast;linarith [rho_bounds.1])
    exact ⟨_,w,e1,hw,p⟩
  by_cases e2 : (d-(f+2))%3=e%3
  · obtain ⟨w,hw,p⟩ := u.lower (l:=f+2) hd (by push_cast;linarith)
      (by push_cast;linarith [rho_bounds.1])
    exact ⟨_,w,e2,hw,p⟩
  by_cases d0 : d=0
  · subst d
    have f0 : f=0 := by simp [f]
    exact ⟨0,0,by omega,by norm_num,u.unit⟩
  have hp : 0<d := by omega
  have nd := no_eq (f:=f+3) (show 0<d+1 by omega)
  push_cast at nd
  rcases lt_or_gt_of_ne nd with le|gt
  · obtain ⟨w,hw,p⟩ := u.upper hp (lt_of_le_of_ne h (Ne.symm (no_eq hp))) le
    exact ⟨_,w,by omega,hw,p⟩
  obtain ⟨w,hw,p⟩ := u.lower (l:=f+3) hd (by push_cast;linarith) (by push_cast;linarith)
  exact ⟨_,w,by omega,hw,p⟩

#print axioms every
end Catalog
end ThreeCubesResearch.ICN.Part

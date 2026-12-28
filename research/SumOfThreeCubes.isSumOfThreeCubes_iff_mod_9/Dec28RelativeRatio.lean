import Dec28RelativeNear
import Dec28RelativeResultant

/-! Choosing the two dilations in prescribed residues while controlling their power ratio. -/
namespace ThreeCubesResearch.CubicBalance

open Filter
open Dickson (Lead)

theorem choose_ratio {s p : ℕ} (hs : s≠0) (hp : p.Prime)
    {L H a : ℤ} (pL : 0<L) (pH : 0<H) (pa : 0<a) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ (u:ZMod p)=0 ∧ (v:ZMod p)=1 ∧
      Near L (H*v^s) (a*u^s) := by
  have ppos := hp.pos
  have g : Lead s (fun i => a*((p:ℤ)*i)^s) (a*(p:ℤ)^s) := by
    simpa using ((Lead.var.scale p).pow s).scale a
  have g' : Lead s (fun i : ℕ => a*((p:ℤ)*↑(i+1))^s) (a*(p:ℤ)^s) := by
    simpa [mul_add] using ((Lead.linear p p).pow s).scale a
  let l : ℝ := L
  let h : ℝ := H
  have pl : 0<l := by unfold l;positivity
  have ph : 0<h := by unfold h;positivity
  have i₁ : l*h/(l+1)<h := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have i₂ : h<(l+1)*h/l := (lt_div_iff₀ pl).mpr (by linarith)
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    (g.window g' (by positivity) hs (by positivity) (i₁.trans i₂))
  let v := p*j+1
  have pv : 0<v := Nat.succ_pos _
  have jv : j≤v^s := (Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ ppos)).trans
    (Nat.le_self_pow hs _)
  obtain ⟨i,hi,hi'⟩ := hj (v^s) jv
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hi
  rw [div_mul_eq_mul_div,lt_div_iff₀ pl] at hi'
  let u := (p:ℤ)*i
  have e : L*H*(v:ℤ)^s < a*u^s*(L+1) := by unfold l h at hi;exact_mod_cast hi
  have e' : a*u^s*L < (L+1)*H*(v:ℤ)^s := by unfold l h at hi';exact_mod_cast hi'
  have pi : 0 < i := by
    by_contra! bad
    have iz : i=0 := by omega
    have h₀ : 0<L*H*(v:ℤ)^s := by positivity
    simp [u,iz,zero_pow hs] at e
    omega
  have u0 : 0<u := by unfold u;positivity
  refine ⟨u,v,u0,by positivity,by simp [u],by simp [v],?_,?_⟩
  · linarith
  by_cases hf : a*u^s≤H*(v:ℤ)^s
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos pL.le (sub_nonpos.mpr hf))
      (by positivity)
  linarith

#print axioms choose_ratio

end ThreeCubesResearch.CubicBalance

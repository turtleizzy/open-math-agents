import Dec27IDRadialField

/-! Uniform control of the projective minors at a noncube prime. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

variable {p : ℕ} [Fact p.Prime] {n l : ℤ}

def F (n : ℤ) (V : Point ℤ) :=
  V 0^3+V 1^3+V 2^3-n*V 3^3

private theorem red {a b : ℤ} (hl : ¬ (p:ℤ)∣l) (h : l*a=(p:ℤ)*b) :
    (a : ZMod p)=0 := by
  have h' := congrArg (fun t : ℤ => (t:ZMod p)) h
  push_cast at h'
  have hu : (l:ZMod p)≠0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr hl
  exact (mul_eq_zero.mp (by simpa using h' : (l:ZMod p)*(a:ZMod p)=0)).resolve_left hu

private theorem first {X W : Point ℤ} {i : Fin 4}
    (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hl : ¬ (p:ℤ)∣l)
    (hx : On n X) (hd : (p:ℤ)∣X 3) (hi : ¬ (p:ℤ)∣X i) (hw : W i=0)
    (h0 : (p:ℤ)∣l*F n W) (h1 : (p:ℤ)∣l*mix n X W) (h2 : (p:ℤ)∣l*mix n W X) :
    ∀ j, (p:ℤ)∣W j := by
  have h0' := red hl h0.choose_spec
  have h1' := red hl h1.choose_spec
  have h2' := red hl h2.choose_spec
  unfold F at h0'
  unfold mix at h1' h2'
  push_cast at h0' h1' h2'
  have hX := congrArg (fun t : ℤ => (t:ZMod p)) hx
  push_cast at hX
  intro j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  exact zero_mark (X:=fun j => (X j : ZMod p)) (Y:=fun j => (W j : ZMod p)) (i:=i)
    hn hX (sub_eq_zero.mp h0') ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd) h1' h2'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr hi) (by simp [hw]) j

theorem lift {X : Point ℤ} {i : Fin 4}
    (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hl : ¬ (p:ℤ)∣l)
    (hx : On n X) (hd : (p:ℤ)∣X 3) (hi : ¬ (p:ℤ)∣X i)
    (r : ℕ) {W : Point ℤ} (hw : W i=0)
    (h0 : (p:ℤ)*((p:ℤ)^r)^3 ∣ l*F n W)
    (h1 : (p:ℤ)*(p:ℤ)^r ∣ l*mix n X W)
    (h2 : (p:ℤ)*((p:ℤ)^r)^2 ∣ l*mix n W X) :
    ∀ j, (p:ℤ)*(p:ℤ)^r ∣ W j := by
  induction r generalizing W with
  | zero =>
    simpa using first hn hl hx hd hi hw (by simpa using h0) (by simpa using h1) (by simpa using h2)
  | succ r ih =>
    have hp : (p:ℤ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h := first hn hl hx hd hi hw ((dvd_mul_right ..).trans h0)
      ((dvd_mul_right ..).trans h1) ((dvd_mul_right ..).trans h2)
    choose V hv using h
    have hv0 : V i=0 := (mul_eq_zero.mp ((hv i).symm.trans hw)).resolve_left hp
    have v0 : (p:ℤ)*((p:ℤ)^r)^3 ∣ l*F n V := by
      obtain ⟨a,ha⟩ := h0
      refine ⟨a,mul_left_cancel₀ (pow_ne_zero 3 hp) ?_⟩
      unfold F at ha ⊢
      simp only [hv,pow_succ (p:ℤ) r] at ha
      linear_combination ha
    have v1 : (p:ℤ)*(p:ℤ)^r ∣ l*mix n X V := by
      obtain ⟨a,ha⟩ := h1
      refine ⟨a,mul_left_cancel₀ hp ?_⟩
      unfold mix at ha ⊢
      simp only [hv,pow_succ (p:ℤ) r] at ha
      linear_combination ha
    have v2 : (p:ℤ)*((p:ℤ)^r)^2 ∣ l*mix n V X := by
      obtain ⟨a,ha⟩ := h2
      refine ⟨a,mul_left_cancel₀ (pow_ne_zero 2 hp) ?_⟩
      unfold mix at ha ⊢
      simp only [hv,pow_succ (p:ℤ) r] at ha
      linear_combination ha
    intro j
    rw [hv,pow_succ']
    exact mul_dvd_mul_left _ (ih hv0 v0 v1 v2 j)

#print axioms lift

end ThreeCubesResearch.ID.Radial

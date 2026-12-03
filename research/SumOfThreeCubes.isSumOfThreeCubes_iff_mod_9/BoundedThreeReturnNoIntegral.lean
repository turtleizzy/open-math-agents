module

public import BoundedThreeReturnCharts
import all BoundedThreeReturnCharts
import all BoundedThreeReturnPolynomial
import Mathlib.Tactic

namespace ThreeCubesResearch.BoundedThreeReturnNoIntegral
open BoundedThreeReturnPolynomial BoundedThreeReturnCharts

set_option maxRecDepth 100000
set_option maxHeartbeats 2400000

private def subParam (s h : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::as => plus [a] (times [s,h] (subParam s h as))

private theorem eval_subParam (s h t : ℤ) (f : List ℤ) :
    eval t (subParam s h f)=eval (s+h*t) f := by
  induction f with
  | nil => rfl
  | cons a as ih =>
    simp only [subParam,eval_plus,eval_times,eval,ih]
    ring

private def PosCoeffs (p : List ℤ) : Prop := 0 < p.headD 0 ∧ p.all (fun v => decide (0 ≤ v))

private theorem eval_nonneg (t : ℤ) (ht : 0 ≤ t) {p : List ℤ}
    (h : p.all (fun v => decide (0 ≤ v))) : 0 ≤ eval t p := by
  induction p with
  | nil => simp [eval]
  | cons a as ih =>
    simp at h
    exact add_nonneg h.1 (mul_nonneg ht (ih (by simpa using h.2)))

private theorem eval_pos (t : ℤ) (ht : 0 ≤ t) {p : List ℤ} (h : PosCoeffs p) :
    0 < eval t p := by
  obtain ⟨h₀,h₁⟩ := h
  cases p with
  | nil => simp at h₀
  | cons a as =>
    simp at h₁
    exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg ht (eval_nonneg t ht (by simpa using h₁.2)))

private def Arc (s h e : ℤ) (d a : List ℤ) : Prop :=
  let a' := (subParam s h a).map (e*·)
  let d' := (subParam s h d).map (h*·)
  PosCoeffs a' ∧ PosCoeffs (plus d' (a'.map (-1*·)))

private theorem arc_avoids {s h e : ℤ} {d a : List ℤ} (z : ℤ) (hz : 0 ≤ z)
    (he : e=1 ∨ e= -1) (hh : h=1 ∨ h= -1) (hA : Arc s h e d a) :
    ¬eval (s+h*z) d ∣ eval (s+h*z) a := by
  obtain ⟨h₁,h₂⟩ := hA
  have p₁ := eval_pos z hz h₁
  have p₂ := eval_pos z hz h₂
  simp only [eval_plus,eval_scale,eval_subParam] at p₁ p₂
  intro bad
  have dvd : h*eval (s+h*z) d ∣ e*eval (s+h*z) a := by
    rcases he with rfl|rfl <;> rcases hh with rfl|rfl <;> simpa using bad
  have := Int.le_of_dvd p₁ dvd
  omega

private def Outside (N : ℕ) (e : ℤ) (d a : List ℤ) : Prop :=
  Arc N 1 e d a ∧ Arc (-N) (-1) e d a ∧
    (List.range (2*N+1)).all fun i => eval ((i:ℤ)-N) a % eval ((i:ℤ)-N) d != 0

private theorem avoids (N : ℕ) (e : ℤ) (he : e=1 ∨ e= -1) {d a : List ℤ}
    (h : Outside N e d a) (t : ℤ) : ¬eval t d ∣ eval t a := by
  obtain ⟨hp,hm,hi⟩ := h
  by_cases huge : (N:ℤ)≤t
  · simpa only [one_mul,add_sub_cancel] using arc_avoids (t-N) (by omega) he (Or.inl rfl) hp
  by_cases tiny : t≤ -(N:ℤ)
  · have h₀ : -(N:ℤ)+(-1)*(-N-t)=t := by ring
    simpa only [h₀] using arc_avoids (-N-t) (by omega) he (Or.inr rfl) hm
  have hi' : (t+N).toNat ∈ List.range (2*N+1) := by simp; omega
  have hl := List.all_eq_true.mp hi _ hi'
  have ht : ((t+N).toNat:ℤ)-N=t := by omega
  simp only [ht,bne_iff_ne] at hl
  exact fun bad => hl (Int.emod_eq_zero_of_dvd bad)

private theorem cert4 : Outside 25 (1) d4 a4 := by
  unfold Outside Arc PosCoeffs d4 a4
  decide +kernel

private theorem cert7 : Outside 35 (1) d7 a7 := by
  unfold Outside Arc PosCoeffs d7 a7
  decide +kernel

private theorem cert10 : Outside 16 (1) d10 a10 := by
  unfold Outside Arc PosCoeffs d10 a10
  decide +kernel

private theorem cert19 : Outside 31 (-1) d19 a19 := by
  unfold Outside Arc PosCoeffs d19 a19
  decide +kernel

/-- The pair (denominator, first numerator) of the four published charts,
ordered by residue 4, 7, 10, 19. -/
public def firstPair (row : Fin 4) (t : ℤ) : ℤ × ℤ := match row with
  | 0 => (eval t d4,eval t a4)
  | 1 => (eval t d7,eval t a7)
  | 2 => (eval t d10,eval t a10)
  | 3 => (eval t d19,eval t a19)

/-- On all four bounded trace charts the first coordinate is nonintegral at
every integer parameter, including parameters outside the selected class mod 4. -/
public theorem no_first_coordinate (row : Fin 4) (t : ℤ) :
    ¬(firstPair row t).1 ∣ (firstPair row t).2 := by
  fin_cases row
  · exact avoids _ _ (Or.inl rfl) cert4 t
  · exact avoids _ _ (Or.inl rfl) cert7 t
  · exact avoids _ _ (Or.inl rfl) cert10 t
  · exact avoids _ _ (Or.inr rfl) cert19 t

#print axioms no_first_coordinate
end ThreeCubesResearch.BoundedThreeReturnNoIntegral

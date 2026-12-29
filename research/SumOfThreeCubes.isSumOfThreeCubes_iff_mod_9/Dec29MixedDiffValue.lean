import Dec29MixedDiffBranch

/-! Exact order of a mixed difference on the chosen branch of a quadratic congruence. -/
namespace ThreeCubesResearch.MixedDiff

open Polynomial XS.Tri

variable {q b u : ℤ} {f g : ℕ → ℤ}

theorem mixed_congr (L : List ℕ) (h : ∀ i, q ∣ b*f i-u*g i) (i : ℕ) :
    q ∣ b*mixed L f i - u*mixed L g i := by
  induction L generalizing f g with
  | nil => exact h i
  | cons a L ih =>
    rw [mixed,mixed]
    apply ih
    intro j
    obtain ⟨x,hx⟩ := h (j+a)
    obtain ⟨y,hy⟩ := h j
    exact ⟨x-y,by linear_combination hx-hy⟩

theorem Exact.transfer {a : ℕ} {x y : ℤ} (h : Exact a y)
    (hb : ¬(3:ℤ) ∣ b) (hu : ¬(3:ℤ) ∣ u) (e : (3:ℤ)^(a+1) ∣ b*x-u*y) : Exact a x := by
  have hh : Exact a (u*y) := by
    simpa only [zero_add] using (Exact.mul (a:=0) (x:=u) ⟨u,by simp,hu⟩ h)
  have hg := hh.adjust e
  exact exact_of (cancel_pow hb hg.dvd)
    (fun h' => hg.not_dvd (dvd_mul_of_dvd_right h' b))

def depth (L : List ℕ) : ℕ := weight L + extra L.length

lemma length_bound (L : List ℕ) : L.length ≤ depth L := by
  suffices h : L.length ≤ weight L from h.trans (Nat.le_add_right _ _)
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    simp only [weight,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem value {A B c : ℤ} (L : List ℕ) (hl : 0 ∉ L)
    (ha : ¬ (3:ℤ) ∣ A) (hb : ¬ (3:ℤ) ∣ B) (hc : ¬ (3:ℤ) ∣ c)
    (hf : ∀ i, (3:ℤ) ∣ f i-1)
    (he : ∀ i, (3:ℤ)^(depth L+1) ∣ B+3*c*i-A*(f i)^2) :
    Exact (depth L) (mixed L f 0) := by
  let n := depth L+1
  have hn : 0 < n := by unfold n; omega
  obtain ⟨P,R,b,hp,bu,sq,hj⟩ := approximant n L.length hn
    ((length_bound L).trans (Nat.le_succ _))
  obtain ⟨x,hx,hc'⟩ := normalize hn hb hc
  have h3 : (3:ℤ) ∣ x := by simpa using hx.dvd
  have h0 : (3:ℤ)^n ∣ B-A*(f 0)^2 := by simpa using he 0
  have hu : ¬(3:ℤ) ∣ f 0 := by have := hf 0;omega
  apply (exact_mixed hx L hl hj).transfer bu hu
  apply mixed_congr
  intro i
  have hev : (3:ℤ) ∣ P.eval (x*i)-b := by
    rw [←hp,coeff_zero_eq_eval_zero]
    apply dvd_trans _ (sub_dvd_eval_sub _ _ _)
    rw [sub_zero]
    exact dvd_mul_of_dvd_left h3 _
  exact compare i ha bu (hf i) (hf 0) hev (he i) h0 hc' (eval_congr sq h3 i)

#print axioms value

end ThreeCubesResearch.MixedDiff

import Mathlib

/-! The budget for powers lost at an intervening law. -/
namespace ThreeCubesResearch.IX.ConeTransfer

/-- The endpoint order comparison needed in the alternating identity. -/
theorem endpoint {e x j c h g : ℕ}
    (hx : e < 2*x) (hh : e < 2*h)
    (hm : x+j ≤ e) (hn : c+h ≤ e)
    (hg : (j < x → g ≤ j) ∧ (c < h → g ≤ c)) :
    g ≤ j ∧ g ≤ c := by
  exact ⟨hg.1 (by omega),hg.2 (by omega)⟩

/-- Both sides of an asymmetric shift. For the reversed direction
the letter y denotes the order of X²Y. -/
theorem lower {l o e k g w y H c d₁ d₂ M A n : ℝ}
    (he : k+g=e) (hv : 0 < w) (hg : 0 ≤ g)
    (hy : y ≤ w) (hh : w+y ≤ H) (hk : 0 ≤ k) (hl : 1 ≤ l)
    (hd : d₁+g*w ≤ d₂) (hd' : g*w ≤ d₁)
    (ha : A = (e+l+1/2)*w-c-k*H)
    (hm : 2*l*w+d₂-c-e*y ≤ M) :
    A < M ∧ (M < A+d₁+(o+n+1)*w → (l-o-3/2)*w + k*(H-w)-e*y < n*w) := by
  have hew := congrArg (fun x : ℝ => x*w) he
  have hey := congrArg (fun x : ℝ => x*y) he
  have h1 := mul_le_mul_of_nonneg_left hh hk
  have h2 := mul_le_mul_of_nonneg_left hy hg
  have h3 := mul_le_mul_of_nonneg_right hl hv.le
  constructor
  · linarith
  · intro ht
    linarith

theorem combined {g e k w v H L R C D A B y t : ℝ}
    (hA : A = (L-g+1/2)*w-C-k*(H-w))
    (hB : B = (R-g+1/2)*v-D-k*(H-v))
    (h1 : (L-3/2)*w+k*(H-w)-e*y < B)
    (h2 : (R-3/2)*v+k*(H-v)-e*t < A)
    (he : 0 ≤ e) (hy : w+y ≤ H) (ht : v+t ≤ H) :
    C+D+(g-2)*(w+v)+(2*k-e)*(2*H-w-v) < 0 := by
  have h := mul_le_mul_of_nonneg_left (show y+t ≤ 2*H-w-v by linarith) he
  linarith

theorem only_one {g : ℕ} {e k w v H C D : ℝ}
    (hg : 1 ≤ g) (hw : 0 < w) (hv : 0 < v) (hq : w ≤ H) (hr : v ≤ H)
    (hk : e ≤ 2*k) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hb : C+D+((g:ℝ)-2)*(w+v)+(2*k-e)*(2*H-w-v) < 0) :
    g = 1 := by
  by_contra hn
  have hg' : 2 ≤ (g:ℝ) := by exact_mod_cast (show 2 ≤ g by omega)
  have h1 := mul_nonneg (sub_nonneg.mpr hg') (add_pos hw hv).le
  have h2 := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 2*H-w-v by linarith)
  linarith

theorem slopes {i j : ℕ} {e k w v H C D : ℝ}
    (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hw : 0 < w) (hv : 0 < v) (hq : w ≤ H) (hr : v ≤ H)
    (hk : 1 ≤ 2*k-e) (hc : 2*((i:ℝ)-1)*w ≤ C) (hd : 2*((j:ℝ)-1)*v ≤ D)
    (hb : C+D+(2*k-e)*(2*H-w-v) < w+v) :
    i = 1 ∧ j = 1 := by
  have h2 := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*H-w-v by linarith)
  have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h3 := mul_le_mul_of_nonneg_right hi' hw.le
  have h4 := mul_le_mul_of_nonneg_right hj' hv.le
  constructor
  · by_contra hn
    have h : 2 ≤ (i:ℝ) := by exact_mod_cast (show 2 ≤ i by omega)
    have h' := mul_le_mul_of_nonneg_right h hw.le
    linarith
  · by_contra hn
    have h : 2 ≤ (j:ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
    have h' := mul_le_mul_of_nonneg_right h hv.le
    linarith

#print axioms endpoint
#print axioms lower
#print axioms combined
#print axioms only_one
#print axioms slopes

end ThreeCubesResearch.IX.ConeTransfer

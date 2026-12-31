import Dec30LGBridge

/-! A single isolated direction reads all smaller moduli from a fixed-constant improvement at its multiples. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


def Reads (T : ℕ → Vec) (b : ℕ) (V : Vec) (Y : ℕ) :=
  ∀ h : ℕ, 0 < h → h ≤ Y → (h:ℤ) ∣ dot V (T b)-dot V (T h)

theorem Alone.equal (a : Alone T b V (Y^3)) (v : Least T b V)
    (w : Row n T) (p : 0 < b) (f : Window T b (Y^3))
    (g : 0 < h) (s : h ≤ Y) : dot V (T b)=dot V (T (b*h)) := by
  let j := Nat.log 2 (h^2)
  have u : 2^j ≤ h^2 := Nat.pow_log_le_self _ (pow_ne_zero 2 g.ne')
  have z : h^2 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply a.bridge v w p f g (j:=j)
  · exact (Nat.mul_le_mul_left h u).trans
      ((le_of_eq (by ring : h*h^2=h^3)).trans (Nat.pow_le_pow_left s 3))
  rw [mul_comm]
  rw [pow_succ] at z
  exact z.le

theorem Alone.reads (a : Alone T b V (Y^3)) (v : Least T b V)
    (w : Row n T) (p : 0 < b) (f : Window T b (Y^3)) :
    Reads T b V Y := by
  intro h g s
  rw [a.equal v w p f g s]
  have z := Seven.dot_dvd V
    (show ∀ i, (h:ℤ) ∣ (T (b*h)-T h) i from
      w.compatible h (b*h) g (by positivity) (dvd_mul_left _ _))
  simp only [dot,Pi.sub_apply] at z ⊢
  convert z using 1
  ring

theorem gain_window (w : Row n T) (p : 0 < b) (r : 0 < Y)
    (f : Window T b (Y^3)) :
    ∃ V, Least T b V ∧ (Reads T b V Y ∨
      ∃ W, On T b W ∧ sz W ≤ (Y:ℤ)^3*sz V ∧ cross V W≠0) := by
  have t : Gain T b := by simpa using f 1 (by decide) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ r.ne'))
  obtain ⟨U,x,_⟩ := t
  obtain ⟨V,v⟩ := x.least
  refine ⟨V,v,?_⟩
  by_cases z : Alone T b V (Y^3)
  · exact Or.inl (z.reads v w p f)
  unfold Alone at z
  push Not at z
  simpa only [Nat.cast_pow] using Or.inr (a:=Reads T b V Y) z

#print axioms Alone.equal
#print axioms Alone.reads
#print axioms gain_window

end
end ThreeCubesResearch.LG

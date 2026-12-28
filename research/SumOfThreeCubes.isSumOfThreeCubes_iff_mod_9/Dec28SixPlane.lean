import Dec28SixLift
import Dec28CompressDensity

/-! An integral plane specified by the target and a free parameter. -/
namespace ThreeCubesResearch.Sixth

open SumOfThreeCubes

def K (n j : ℤ) := 2 * coeff (A n j) (B n j)
def form (n j c m : ℤ) := m^3+K n j*c^3
def bin (n j c d : ℤ) := form n j c (B n j*d-c*A n j^2)

variable {n j c d m c' d' m' r : ℤ}

theorem bin_image (n j c d : ℤ) :
    bin n j c d=(A n j*d-c*B n j^2)^3+(-A n j*d-c*B n j^2)^3+
      (B n j*d+c*A n j^2)^3 := by
  have h := shift (a:=A n j) (b:=B n j) (c:=c)
    (r:=A n j*d) (m:=B n j*d-c*A n j^2) (by ring)
  unfold bin form K
  unfold level at h
  linear_combination h

theorem image (n j c d : ℤ) : IsSumOfThreeCubes (bin n j c d) :=
  ⟨_,_,_,bin_image n j c d⟩

theorem form_move (e : c ≡ c' [ZMOD r]) (f : m ≡ m' [ZMOD r]) :
    form n j c m ≡ form n j c' m' [ZMOD r] :=
  (f.pow 3).add ((e.pow 3).mul_left (K n j))

theorem bin_move (e : c ≡ c' [ZMOD r]) (f : d ≡ d' [ZMOD r]) :
    bin n j c d ≡ bin n j c' d' [ZMOD r] :=
  form_move e ((f.mul_left _).sub (e.mul_right _))

theorem back (h : IsCoprime r (B n j)) (he : form n j c m ≡ n [ZMOD r]) :
    ∃ d, bin n j c d ≡ n [ZMOD r] := by
  obtain ⟨u,v,uv⟩ := h
  refine ⟨v*(m+c*A n j^2), (form_move (Int.ModEq.refl c) ?_).trans he⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u*(m+c*A n j^2),?_⟩
  linear_combination -(m+c*A n j^2)*uv

def Good (n : ℤ) : Prop :=
  ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) ∧ ¬4∣n ∧ ¬9∣n ∧
    ∀ p : ℕ, p.Prime → 5≤p → (p:ℤ)∣n → ∃ x : ZMod p, x^3=2

def At (n j : ℤ) (p k : ℕ) : Prop :=
  ∃ c d : ℤ, bin n j c d ≡ n [ZMOD (p:ℤ)^k] ∧ ((p:ℤ)∣n → ¬(p:ℤ)∣c)

def Local (n j : ℤ) : Prop := ∀ p : ℕ, p.Prime → ∀ k : ℕ, At n j p k

#print axioms image

end ThreeCubesResearch.Sixth

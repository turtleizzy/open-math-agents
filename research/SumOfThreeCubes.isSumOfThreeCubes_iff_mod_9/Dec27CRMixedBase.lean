import Dec28SixPair
import Dec27CRSplitCRT

/-! A monic binary section with a nonzero mixed term. -/
namespace ThreeCubesResearch.CRMixed
open SumOfThreeCubes

def C (b : ℤ) := (1+b^3)/2
def B (b : ℤ) := (1-b^6)/4
def F (b m s : ℤ) := m^3+6*b^4*m*s^2+B b*s^3

def X (b m s : ℤ) := m-b^2*s
def Y (b m s : ℤ) := b*m+C b*s
def Z (b m s : ℤ) := s-Y b m s

variable {b m s r m' s' n : ℤ}

theorem twice (h : Odd b) : 2*C b=1+b^3 := by
  obtain ⟨k,hk⟩ := h.pow (n:=3)
  unfold C
  omega

theorem four (h : Odd b) : 4*B b=1-b^6 := by
  have e : 4*(C b*(1-C b))=1-b^6 := by
    linear_combination (1-b^3-2*C b)*(twice h)
  unfold B
  omega

theorem image (h : Odd b) (m s : ℤ) :
    F b m s=(X b m s)^3+(Y b m s)^3+(Z b m s)^3 := by
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  unfold F X Z Y
  linear_combination s^3*(four h)-3*s^2*(4*b*m+(2*C b+b^3-1)*s)*(twice h)

theorem represents (h : Odd b) (e : F b m s=n) : IsSumOfThreeCubes n :=
  ⟨_,_,_,e.symm.trans (image h m s)⟩

theorem normal (h : Odd b) (m s : ℤ) :
    2*b*X b m s+(3*b^3-1)*Y b m s+(3*b^3+1)*Z b m s=0 := by
  unfold X Z Y
  linear_combination -s*(twice h)

theorem primitive (b : ℤ) (h : IsCoprime m s) :
    Compress.Primitive (X b m s) (Y b m s) (Z b m s) := by
  intro p hp dx dy dz
  have ds : (p:ℤ)∣s := by simpa [Z] using dvd_add dz dy
  have dm : (p:ℤ)∣m := by
    rw [show m=X b m s+b^2*s by unfold X;ring]
    exact dvd_add dx (dvd_mul_of_dvd_right ds (b^2))
  exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (h.isUnit_of_dvd' dm ds)

theorem move (e : m ≡ m' [ZMOD r]) (f : s ≡ s' [ZMOD r]) :
    F b m s ≡ F b m' s' [ZMOD r] :=
  ((e.pow 3).add ((e.mul_left (6*b^4)).mul (f.pow 2))).add ((f.pow 3).mul_left _)

def At (b n : ℤ) (p k : ℕ) : Prop :=
  ∃ m s : ℤ, F b m s ≡ n [ZMOD (p:ℤ)^k] ∧ ((p:ℤ)∣n → ¬(p:ℤ)∣s)

#print axioms image
#print axioms normal
#print axioms primitive
end ThreeCubesResearch.CRMixed

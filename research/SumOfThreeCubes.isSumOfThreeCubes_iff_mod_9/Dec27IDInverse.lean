import Dec27IDTwistResidue

/-! Explicit inverse to the twist construction when its parameter can vary. -/
namespace ThreeCubesResearch.ID.Twist.Inverse

def norm (n S t : ℚ) := (1-S*t)^3 + n*t^3
def gate (n S t : ℚ) := n*t^2 - S*(1-S*t)^2
def turn (n S U B t : ℚ) := 3*U*B^2*norm n S t/n
def first (n S B t : ℚ) := n / (3*B*gate n S t)
def second (n S t : ℚ) := n*t / gate n S t
def third (n S t : ℚ) := -n*(1-S*t) / gate n S t
def denominator (n S t : ℚ) := n^2 * norm n S t / (gate n S t)^2
def auxiliary (n S t : ℚ) := (n*t+S^2*(1-S*t))/n

variable {n S U B C t : ℚ}

theorem ratio (hn : n ≠ 0) (hB : B ≠ 0) (hd : gate n S t ≠ 0) :
    second n S t / first n S B t = 3*B*t := by
  unfold second first
  field_simp

theorem mark (hn : n ≠ 0) (hU : U ≠ 0) (hB : B ≠ 0)
    (hs : S^3 = n + 3*U*B*C) (hd : gate n S t ≠ 0) (hv : norm n S t ≠ 0) :
    Mark n (turn n S U B t) (first n S B t) (second n S t) (third n S t)
      (denominator n S t) S (auxiliary n S t) U B C := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold first; positivity
  · unfold turn; positivity
  · unfold denominator; positivity
  · unfold denominator second third
    field_simp
    unfold norm gate
    ring
  · unfold denominator second third
    field_simp
    unfold norm gate
    ring
  · unfold denominator auxiliary second third
    field_simp
    unfold norm gate
    ring
  · unfold denominator turn first
    field_simp
  · unfold second first third
    field_simp
    ring
  · have he : 3*turn n S U B t*first n S B t*C =
        (S^3-n)*norm n S t/gate n S t := by
      rw [hs]
      unfold turn first
      field_simp
      ring
    rw [he]
    unfold second third auxiliary
    field_simp
    unfold norm gate
    ring

theorem image {n x y z : ℤ} (hn : n ≠ 0) (hU : x+y ≠ 0) (hB : y+z ≠ 0)
    (he : x^3+y^3+z^3=n) (t : ℚ)
    (hd : gate n ((x:ℚ)+y+z) t ≠ 0) (hv : norm n ((x:ℚ)+y+z) t ≠ 0) :
    Image n x y z (turn n ((x:ℚ)+y+z) ((x:ℚ)+y) ((y:ℚ)+z) t) 1 := by
  have he' : (x:ℚ)^3+y^3+z^3=(n:ℚ) := by exact_mod_cast he
  have hs : ((x:ℚ)+y+z)^3=n+3*((x:ℚ)+y)*((y:ℚ)+z)*((x:ℚ)+z) := by
    linear_combination he'
  have hm := mark (Int.cast_ne_zero.mpr hn)
    (show (x:ℚ)+y ≠ 0 by exact_mod_cast hU) (show (y:ℚ)+z ≠ 0 by exact_mod_cast hB)
    hs hd hv
  have heq := hm.defect.symm.trans (by
    rw [show (x:ℚ)+y+(y+z)+(x+z)-2*(x+y+z)=0 by ring,mul_zero])
  unfold Image
  simp only [one_pow,mul_one]
  refine ⟨one_ne_zero,_,_,_,_,_,_,_,_,_,hm,heq,?_,?_,?_⟩
  all_goals ring

#print axioms ratio
#print axioms mark
#print axioms image

end ThreeCubesResearch.ID.Twist.Inverse

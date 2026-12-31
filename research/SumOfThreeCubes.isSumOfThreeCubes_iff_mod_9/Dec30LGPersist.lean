import Dec30LGRelation

/-! Relations of bounded height lift from distant dyadic multiples to exact relations among charges. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

structure Persist (T : ℕ → Vec) (b J t : ℕ) (V : Vec) : Prop where
  pos : 0 < t
  base : Least T (b*t) V
  gain : Gain T (b*t)
  eq : dot V (T (b*t*J))=dot V (T (b*t))

def value (T : ℕ → Vec) (b t : ℕ) (V : Vec) := 3*dot V (T (b*t))

theorem Persist.value_le (a : Persist T b J t V) :
    |value T b t V| ≤ (b:ℤ)^2*(t:ℤ)^2 := by
  have u := a.base.gain a.gain
  unfold value
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
  rw [Nat.cast_mul] at u
  have := mul_nonneg (sz_nonneg V) (sz_nonneg (T (b*t)))
  linarith only [Seven.dot_le V (T (b*t)),u,this]

theorem Persist.at_base (a : Persist T b J t V) (s : Row n T) (p : 0 < b) :
    On T b V := a.base.onLine.down s (dvd_mul_right _ _) (mul_pos p a.pos)

theorem Persist.compare (a : Persist T b J t V) (s : Row n T) (p : 0 < b)
    (j : 0 < J) : value T b t V ≡ 3*dot V (T (b*J)) [ZMOD (b:ℤ)^2*J] := by
  have d := (a.at_base s p).accuracy s p j a.pos
  rw [←mul_assoc,a.eq,mul_sub] at d
  exact Int.modEq_iff_dvd.mpr d

theorem scale_eq (s : Row n T) (p : 0 < b) (j : 0 < J)
    (a : Persist T b J t V) (c : Persist T b J g W) (d : Persist T b J l U)
    (e : x • V+y • W=w • U)
    (r : |x| *(t:ℤ)^2+|y| *(g:ℤ)^2+|w| *(l:ℤ)^2 < (J:ℤ)) :
    x*value T b t V+y*value T b g W=w*value T b l U := by
  have v (Z : Vec) : x*(3*dot V Z)+y*(3*dot W Z)=w*(3*dot U Z) := by
    have z := congrArg (fun B => dot B Z) e
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at z ⊢
    linear_combination 3*z
  have z := ((a.compare s p j).mul_left x).add ((c.compare s p j).mul_left y)
  rw [v] at z
  have k := z.trans ((d.compare s p j).mul_left w).symm
  by_contra ne
  have f : (b:ℤ)^2*J ≤ |w*value T b l U-(x*value T b t V+y*value T b g W)| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))) ((dvd_abs _ _).mpr k.dvd)
  apply (not_lt_of_ge f)
  apply (abs_sub _ _).trans_lt
  apply (add_le_add le_rfl (abs_add_le _ _)).trans_lt
  rw [abs_mul,abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left d.value_le (abs_nonneg w))
    (add_le_add (mul_le_mul_of_nonneg_left a.value_le (abs_nonneg x))
      (mul_le_mul_of_nonneg_left c.value_le (abs_nonneg y)))).trans_lt
  linarith only [mul_lt_mul_of_pos_left r (by positivity : (0:ℤ) < (b:ℤ)^2)]

#print axioms Persist.compare
#print axioms scale_eq

end
end ThreeCubesResearch.LG

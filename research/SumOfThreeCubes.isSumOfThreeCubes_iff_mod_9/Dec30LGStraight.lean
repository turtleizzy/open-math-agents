import Dec30LGPersist

/-! Comparing shortest directions at different starting moduli with a common large multiplier. -/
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

theorem Least.between (a : Least T (b*t) V) (u : On T (b*g) W) (s : Row n T)
    (p : 0 < b) (ht : 0 < t) (g0 : 0 < g) : sz V ≤ (t:ℤ)*sz W := by
  have z := (u.down s (dvd_mul_right _ _) (mul_pos p g0)).up s p ht
  simpa only [sc_sz,abs_of_nonneg (Int.natCast_nonneg _)] using a.small _ z

theorem Persist.bound (a : Persist T b J t V) (d : Persist T b J g W) (s : Row n T)
    (p : 0 < b) : |value T b g V| ≤ (b:ℤ)^2*((t:ℤ)*g^2) := by
  have k := a.base.between d.base.onLine s p a.pos d.pos
  have v := d.base.gain d.gain
  rw [Nat.cast_mul] at v
  have u : 9*sz W*sz (T (b*g)) ≤ (b:ℤ)^2*(g:ℤ)^2 := by
    linarith only [v,mul_nonneg (sz_nonneg W) (sz_nonneg (T (b*g)))]
  rw [value,abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
  linarith only [Seven.dot_le V (T (b*g)),mul_le_mul_of_nonneg_left u (Int.natCast_nonneg t),
    mul_le_mul_of_nonneg_right k (sz_nonneg (T (b*g)))]

theorem Persist.align (a : Persist T b J t V) (d : Persist T b J g W) (s : Row n T)
    (p : 0 < b) (j : 0 < J) (l : t^2+t*g^2 < J) (z : cross V W=0) :
    dot V (T (b*t))=dot V (T (b*g)) := by
  have e := (a.at_base s p).accuracy s p j d.pos
  have v := same_line d.base.onLine.1 z d.eq
  rw [←mul_assoc,v,mul_sub] at e
  have f : value T b g V ≡ 3*dot V (T (b*J)) [ZMOD (b:ℤ)^2*J] := Int.modEq_iff_dvd.mpr e
  have u := (a.compare s p j).trans f.symm
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  change value T b t V=value T b g V
  by_contra ne
  have h : (b:ℤ)^2*J ≤ |value T b g V-value T b t V| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))) ((dvd_abs _ _).mpr u.dvd)
  apply not_lt_of_ge h
  apply (abs_sub _ _).trans_lt
  apply (add_le_add (a.bound d s p) a.value_le).trans_lt
  rw [add_comm,←mul_add]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast l) (by positivity)

theorem independent {a c : ℤ} (l : cross V W ≠ 0) (e : a • V+c • W=0) : a=0 ∧ c=0 := by
  have y : cross V (a • V+c • W)=c • cross V W := by
    funext j
    fin_cases j <;> simp [cross] <;> ring
  rw [e] at y
  have z : cross V 0=0 := swap_zero (cross_zero _)
  rw [z] at y
  have k := (smul_eq_zero.mp y.symm).resolve_right l
  rw [k,zero_smul,add_zero] at e
  exact ⟨(smul_eq_zero.mp e).resolve_right (fun w => l (by rw [w,cross_zero])),k⟩

#print axioms Persist.align
#print axioms independent

end
end ThreeCubesResearch.LG

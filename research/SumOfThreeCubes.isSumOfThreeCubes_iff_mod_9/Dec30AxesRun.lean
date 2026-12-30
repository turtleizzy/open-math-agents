import Dec30AxesBasis

/-! A fixed finite progression of primitive directions on each short basis. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {P X j : ℕ} {a c R x y : ℤ}

def run (p ℓ j i : ℕ) : ℤ := (j:ℤ)+↑(p*ℓ:ℕ)*(i:ℤ)

theorem room_width (pp : 0< p) (pq : 0<ℓ) (pb : 0< b) (c : 4*(p*ℓ)≤ P)
    (z : j≤ p*ℓ) (i : Slots (order b)) (l : |x|≤2*R) (r : |y|≤2*R) :
    |x+run p ℓ j i*y|≤ Ladder.width (order b) P*R := by
  have rn : 0≤ R := by have := abs_nonneg x;omega
  have u : 0≤ run p ℓ j i := by unfold run;positivity
  have t : (i.val:ℤ)≤2*order b := by exact_mod_cast (show i.val≤2*order b by omega)
  have z1 : (j:ℤ)≤(↑(p*ℓ:ℕ):ℤ) := by exact_mod_cast z
  have z2 : 4*(↑(p*ℓ:ℕ):ℤ)≤(P:ℤ) := by exact_mod_cast c
  have z3 : 1≤(↑(p*ℓ:ℕ):ℤ) := by exact_mod_cast Nat.mul_pos pp pq
  have z4 : (1:ℤ)≤ order b := by have := scales pb;omega
  have e : 2+run p ℓ j i*2≤ Ladder.width (order b) P := by
    unfold run Ladder.width
    nlinarith [mul_le_mul_of_nonneg_left t (show 0≤(↑(p*ℓ:ℕ):ℤ) by omega),
      mul_le_mul_of_nonneg_right z2 (show 0≤(order b:ℤ) by omega),
      le_mul_of_one_le_right (show 0≤(↑(p*ℓ:ℕ):ℤ) by omega) z4]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg u]
  exact (add_le_add l (mul_le_mul_of_nonneg_left r u)).trans
    ((show 2*R+run p ℓ j i*(2*R)=(2+run p ℓ j i*2)*R by ring).le.trans
      (mul_le_mul_of_nonneg_right e rn))

theorem run_area {u v : ℤ} (k : x*v-y*u=(B:ℤ))
    (w : Twin D A E p ℓ) (s : Smooth p ℓ B)
    (l : Clean p (x+(j:ℤ)*u) (y+(j:ℤ)*v))
    (r : Clean ℓ (x+(j:ℤ)*u) (y+(j:ℤ)*v)) (i : ℕ) :
    IsCoprime (x+run p ℓ j i*u) (y+run p ℓ j i*v) := by
  refine smooth_clean w.left.prime w.right.prime s (u:=u) (v:=v)
    (by linear_combination k) ?_ ?_
  · rw [run,add_mul,add_mul,←add_assoc,←add_assoc]
    exact l.stay (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)) _)
  · rw [run,add_mul,add_mul,←add_assoc,←add_assoc]
    exact r.stay (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) _)

theorem run_inj {u v : ℤ} {i k : ℕ} (pp : 0< p) (pq : 0<ℓ) (bp : 0< B)
    (h : x*v-y*u=(B:ℤ))
    (e : (x+run p ℓ j i*u)*(y+run p ℓ j k*v)=(x+run p ℓ j k*u)*(y+run p ℓ j i*v)) :
    i=k := by
  have d : ((↑(p*ℓ:ℕ):ℤ)*B)*((k:ℤ)-i)=0 := by
    unfold run at e
    linear_combination e - ↑(p*ℓ:ℕ)*(k-i:ℤ)*h
  have := (mul_eq_zero.mp d).resolve_left (by positivity)
  omega

#print axioms room_width
#print axioms run_area
#print axioms run_inj

end ThreeCubesResearch.Axes

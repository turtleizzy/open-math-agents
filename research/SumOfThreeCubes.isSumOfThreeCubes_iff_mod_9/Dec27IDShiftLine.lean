import Dec27IDShiftFlat

/-! A hard 3-adic class on the auxiliary norm hypersurface admits no nontrivial line. -/
namespace ThreeCubesResearch.IDShift
open NormGrid

variable {m n r s t x y z a b c u v w : ℤ}

private theorem infinite_div (k : ℤ) (h : ∀ i : ℕ, (3:ℤ)^i∣k) : k=0 := by
  by_contra hk
  have hl := Int.le_of_dvd (abs_pos.mpr hk) ((dvd_abs ..).mpr (h k.natAbs))
  have hu : (k.natAbs:ℤ)<3^k.natAbs := by
    exact_mod_cast Nat.lt_pow_self (by decide : (1:ℕ)<3) (n:=k.natAbs)
  rw [Int.natCast_natAbs] at hu
  exact hu.not_ge hl

theorem Flat.zero (h : Flat m r s t x y z b c u v w) (hm : ¬3∣m) (hp : Profile x y z) :
    b=0 ∧ c=0 ∧ u=0 ∧ v=0 ∧ w=0 := by
  have hall (k : ℕ) : 3^k∣b ∧ 3^k∣c ∧ 3^k∣u ∧ 3^k∣v ∧ 3^k∣w := by
    induction k generalizing b c u v w with
    | zero => simp
    | succ k ih =>
      obtain ⟨B,C,U,V,W,rfl,rfl,rfl,rfl,rfl,h'⟩ := h.shrink hm hp
      obtain ⟨hB,hC,hU,hV,hW⟩ := ih h'
      rw [pow_succ']
      exact ⟨mul_dvd_mul (dvd_refl 3) hB,mul_dvd_mul (dvd_refl 3) hC,
        mul_dvd_mul (dvd_refl 3) hU,mul_dvd_mul (dvd_refl 3) hV,mul_dvd_mul (dvd_refl 3) hW⟩
  exact ⟨infinite_div b (fun i => (hall i).1),infinite_div c (fun i => (hall i).2.1),
    infinite_div u (fun i => (hall i).2.2.1),infinite_div v (fun i => (hall i).2.2.2.1),
    infinite_div w (fun i => (hall i).2.2.2.2)⟩

def Line (n r s t x y z a b c u v w : ℤ) : Prop :=
  ∀ i j : ℤ, valid n (i*r+j*a) (i*s+j*b) (i*t+j*c) (i*x+j*u) (i*y+j*v) (i*z+j*w)

theorem Line.flat (h : Line (3*m) r s t x y z 0 b c u v w) :
    Flat m r s t x y z b c u v w := by
  have h0 := h 1 0
  have h1 := h 0 1
  have hp := h 1 1
  have hm := h 1 (-1)
  simp only [valid,N] at h0 h1 hp hm
  constructor
  · linear_combination h1
  · apply mul_left_cancel₀ (by decide : (6:ℤ)≠0)
    linear_combination hp-hm-2*h1
  · apply mul_left_cancel₀ (by decide : (6:ℤ)≠0)
    linear_combination hp+hm-2*h0

theorem Line.subtract (h : Line n r s t x y z a b c u v w) :
    Line n r s t x y z 0 (r*b-a*s) (r*c-a*t) (r*u-a*x) (r*v-a*y) (r*w-a*z) := by
  intro i j
  convert h (i-j*a) (j*r) using 1 <;> ring

theorem Line.trivial (hn : hard n) (hm : ¬3∣N n ⟨r,s,t⟩)
    (h : Line n r s t x y z a b c u v w) :
    r≠0 ∧ r*b=a*s ∧ r*c=a*t ∧ r*u=a*x ∧ r*v=a*y ∧ r*w=a*z := by
  have hp : valid n r s t x y z := by simpa using h 1 0
  have hprof := profile hn hm hp
  obtain ⟨k,hk⟩ : 3∣n := by unfold hard at hn;omega
  have hk3 : ¬3∣k := by unfold hard at hn;omega
  subst n
  have hr : r≠0 := by
    rintro rfl
    apply hm
    exact ⟨k*s^3+3*k^2*t^3,by simp only [N];ring⟩
  exact ⟨hr,by simpa only [sub_eq_zero] using (h.subtract.flat.zero hk3 hprof)⟩

#print axioms Flat.zero
#print axioms Line.trivial
end ThreeCubesResearch.IDShift

import Dec30LGCrossing
import Dec30LGNoGap

/-! A rectangular array of moduli, with step ratios dividing six in both directions. -/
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

variable {C₀ : ℤ} {R₀ W₀ V₀ : ℕ}

variable {P₀ : Vec} {d₀ q₀ B₀ m₀ : ℤ}


open Axes
variable {X₀ Y₀ : Site}


def weight (h : ℕ) (x : Site) : ℕ := h*2^x.1*3^x.2

def place (b h : ℕ) (x : Site) := b*weight h x

theorem right_dvd (r : Near X₀ Y₀) (b h : ℕ) :
    place b h X₀ ∣ place b h Y₀ * 6 := by
  unfold place weight
  rw [show b*(h*2^Y₀.1*3^Y₀.2)*6 = b*(h*2^(Y₀.1+1)*3^(Y₀.2+1)) by
    rw [pow_succ,pow_succ];ring]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ r.1)) (pow_dvd_pow _ r.2.2.1))

structure Net (Y h k j : ℕ) : Prop where
  yp : 601 ≤ Y
  hp : 0 < h
  hl : h ≤ Y
  left : Y^4 ≤ 2^k
  right : 2^k ≤ Y^5
  front : Y^40 ≤ 3^j
  back : 3^j ≤ Y^41

theorem net (y : 601 ≤ Y) (p : 0 < h) (l : h ≤ Y) :
    ∃ k j, Net Y h k j := by
  obtain ⟨k,r,s⟩ := power_band (by decide : 1 < (2:ℕ)) (by omega : 2 ≤ Y) 4
  obtain ⟨j,t,v⟩ := power_band (by decide : 1 < (3:ℕ)) (by omega : 3 ≤ Y) 40
  exact ⟨k,j,y,p,l,r,s,t,v⟩

theorem Net.kpos (a : Net Y h k j) : 0 < k := by
  by_contra! z
  have := a.left
  have h : 1 < Y^4 := one_lt_pow₀ (by have := a.yp;omega) (by decide)
  rw [Nat.eq_zero_of_le_zero z,pow_zero] at this
  exact h.not_ge this

theorem Net.two (a : Net Y h k j) (e : g ≤ k+k) : h*2^g ≤ Y^11 := by
  have d : 2^g ≤ Y^10 := calc
    _ ≤ 2^(k+k) := Nat.pow_le_pow_right (by decide) e
    _ = 2^k*2^k := pow_add _ _ _
    _ ≤ Y^5*Y^5 := Nat.mul_le_mul a.right a.right
    _ = Y^10 := (pow_add Y 5 5).symm
  exact (Nat.mul_le_mul a.hl d).trans (le_of_eq (pow_succ' Y 10).symm)

theorem Net.pos (a : Net Y h k j) (x : Site) : 0 < weight h x := by
  unfold weight
  have := a.hp
  positivity

theorem Net.bound (a : Net Y h k j) (v : Inside (k+k) j X₀) :
    weight h X₀ ≤ Y^55 := by
  have d := (Nat.pow_le_pow_right (by decide : 0 < 3) v.2).trans a.back
  exact (Nat.mul_le_mul (a.two v.1) d).trans
    ((le_of_eq (pow_add Y 11 41).symm).trans
      (Nat.pow_le_pow_right (by have := a.yp;omega) (by decide)))

theorem Net.base (a : Net Y h k j) (v : Inside (k+k) j X₀) (f : X₀.2=0) :
    weight h X₀ ≤ Y^11 := by simpa [weight,f] using a.two v.1

theorem Net.middle (a : Net Y h k j) (v : t ≤ j) :
    weight h (k,t) ≤ Y^55 := a.bound ⟨by dsimp;omega,v⟩

#print axioms Net.bound
#print axioms right_dvd

end
end ThreeCubesResearch.LG

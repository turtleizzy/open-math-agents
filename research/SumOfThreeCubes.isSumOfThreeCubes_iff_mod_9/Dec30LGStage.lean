import Dec30LGOutput
import Dec29FXRigidScale
import Dec29FXMeshFamily

/-! The failure of recovery on a window forces two independent short directions at every site. -/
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

def Saving (C : ℤ) (T : ℕ → Vec) (q : ℕ) :=
  ∃ V, On T q V ∧ C*sz V*sz (T q)<(q:ℤ)^2

def Range (C : ℤ) (T : ℕ → Vec) (b L : ℕ) :=
  ∀ m : ℕ, 0 < m → m ≤ L → Saving C T (b*m)

def Deep (T : ℕ → Vec) (b Y : ℕ) :=
  ∃ V, On T b V ∧ (Y:ℤ)^64*sz V^3 ≤ (b:ℤ)^2

def HasOdd (N : Vec) := ∃ i, ¬(2:ℤ) ∣ N i

structure Stage (T : ℕ → Vec) (b Y : ℕ) : Prop where
  base : 0 < b
  low : 601 ≤ Y
  top : Range 1000000 T b (Y^58)
  deep : Deep T b Y

theorem Saving.weaken (a : Saving C T q) (e : K ≤ C) : Saving K T q := by
  obtain ⟨V,v,h⟩ := a
  exact ⟨V,v,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e (sz_nonneg _)) (sz_nonneg _)) h⟩

theorem Stage.yp (a : Stage T b Y) : 0 < Y := (by decide : 0 < 601).trans_le a.low

theorem Stage.save (a : Stage T b Y) (p : 0 < m) (l : m ≤ Y^55) :
    Saving 1000000 T (b*m) :=
  a.top m p (l.trans (pow_le_pow_right₀ a.yp (by decide)))

theorem Stage.window (a : Stage T b Y) (p : 0 < m) (l : m ≤ Y^55) :
    Window T (b*m) (Y^3) := by
  intro t u e
  rw [mul_assoc]
  apply Saving.weaken (C:=1000000) _ (by decide)
  exact a.top (m*t) (mul_pos p u)
    ((Nat.mul_le_mul l e).trans (le_of_eq (pow_add Y 55 3).symm))

theorem Stage.second (a : Stage T b Y) (s : Row n T) (p : 0 < m) (l : m ≤ Y^55)
    (z : ¬Output T b Y (Y^55)) :
    ∃ U W, Least T (b*m) U ∧ On T (b*m) W ∧
      sz W ≤ (Y:ℤ)^3*sz U ∧ cross U W≠0 := by
  obtain ⟨U,u,r⟩ := gain_window s (mul_pos a.base p) a.yp (a.window p l)
  rcases r with r|⟨W,w,e,f⟩
  · exact (z ⟨m,p,l,U,u,r⟩).elim
  exact ⟨U,W,u,w,e,f⟩

theorem Stage.short (a : Stage T b Y) (d : Least T b V) :
    (Y:ℤ)^64*sz V^3 ≤ (b:ℤ)^2 := by
  obtain ⟨U,u,t⟩ := a.deep
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sz_nonneg _) (d.small _ u) _)
    (by positivity : (0:ℤ) ≤ (Y:ℤ)^64)).trans t

theorem odd_part (nz : V ≠ 0) : ∃ N : Vec, HasOdd N ∧ ∀ U, dot V U=0 → dot N U=0 := by
  obtain ⟨d,N,W,p,e,o⟩ := MeshSharp.primitive nz
  refine ⟨N,?_,fun U u => ?_⟩
  · by_contra z
    unfold HasOdd at z
    push Not at z
    have f := Seven.dot_dvd W z
    rw [o] at f
    exact (by decide : ¬(2:ℤ) ∣ 1) f
  rw [e,SCrit.dot_sc] at u
  exact (mul_eq_zero.mp u).resolve_left p.ne'

#print axioms Stage.second
#print axioms odd_part

end
end ThreeCubesResearch.LG

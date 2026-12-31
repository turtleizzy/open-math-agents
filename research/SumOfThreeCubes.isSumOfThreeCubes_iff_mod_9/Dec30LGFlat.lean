import Dec30LGPrime

/-! If a shortest direction fails to read all small moduli, it supplies a residue for the direction at the base. -/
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

structure Flat (T : ℕ → Vec) (b Y J : ℕ) (N : Vec) : Prop where
  nz : N ≠ 0
  low : 601 ≤ Y
  big : Y^15 ≤ J
  get : ∀ m : ℕ, 0 < m → m ≤ Y^5 → ∃ V, Persist T b J m V ∧ dot N V=0

theorem Flat.room (a : Flat T b Y J N) (l : m ≤ Y^4) (e : h ≤ Y) :
    600*m^3*h^2 < J := by
  have z := a.low
  have p : 0 < Y := by omega
  apply lt_of_lt_of_le _ a.big
  calc
    _ ≤ 600*(Y^4)^3*Y^2 := by gcongr
    _ < Y*(Y^4)^3*Y^2 := by gcongr;omega
    _ = _ := by ring

theorem Flat.large (a : Flat T b Y J N) : 0 < J :=
  lt_of_lt_of_le (pow_pos ((by decide : 0 < 601).trans_le a.low) _) a.big

theorem Flat.split (a : Flat T b Y J N) (s : Row n T) (p : 0 < b)
    (v : Persist T b J 1 V) (vn : dot N V=0)
    (o : Persist T b J m U) (un : dot N U=0) (l : m ≤ Y^4) :
    Reads T (b*m) U Y ∨ ∃ r : ℤ, r≠0 ∧ |r| ≤ 200*(Y:ℤ) ∧
        (m:ℤ) ∣ 3*r*(dot V (T b)-dot V (T (b*m))) := by
  by_cases ok : Reads T (b*m) U Y
  · exact Or.inl ok
  unfold Reads at ok
  push Not at ok
  obtain ⟨h,hp,e,bad⟩ := ok
  have m0 := o.pos
  have d : m*h ≤ Y^5 := (Nat.mul_le_mul l e).trans (by rw [←pow_succ])
  obtain ⟨W,t,w⟩ := a.get (m*h) (mul_pos m0 hp) d
  have r := a.room l e
  have z : cross U W ≠ 0 := by
    intro c
    have k : m^2+m*(m*h)^2 < J := by
      have y : m^2 ≤ m^2*(m*h^2) := Nat.le_mul_of_pos_right _ (by positivity)
      have u : 0 < m^3*h^2 := by positivity
      nlinarith only [y,r,u]
    have f := o.align t s p a.large k c
    apply bad
    rw [f]
    exact dot_change s U ((dvd_mul_left h m).trans (dvd_mul_left _ b)) (by positivity)
  obtain ⟨r,n,c,g⟩ := o.separate t v s p a.large hp r a.nz un vn w z
  exact Or.inr ⟨r,n,c.trans (by gcongr),g⟩

#print axioms Flat.split

end
end ThreeCubesResearch.LG

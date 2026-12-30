import Dec30LFPlanes
import Dec30SCritLattice

/-! Testing all directions at square precision lets one divide out the content of a direction. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


variable {s t h : ℕ}

def expr (n : ℤ) (X V : Vec) (i : Fin 3) : ℤ := n*V i-dot V X*(X i)^2

def Prim (V : Vec) := ∀ p : ℕ, p.Prime → ¬ ∀ i, (p:ℤ) ∣ V i

omit [NeZero q] in
theorem expr_mul (n : ℤ) (X V : Vec) (s : ℕ) (i : Fin 3) :
    expr n X ((s:ℤ) • V) i = (s:ℤ)*expr n X V i := by
  simp [expr,dot]
  ring

omit [NeZero q] in
theorem Touch.up (h : Touch n B X V) (d : q ∣ s*B) : Touch n q X ((s:ℤ) • V) := by
  intro i
  change (q:ℤ) ∣ expr n X _ i
  rw [expr_mul]
  apply (Int.natCast_dvd_natCast.mpr d).trans
  rw [Nat.cast_mul]
  exact mul_dvd_mul_left _ (h i)

omit [NeZero q] in
theorem Close.up (h : Close C q B X V) (d : D ∣ s*B) :
    Close C q D X ((s:ℤ) • V) := by
  obtain ⟨z,g,k⟩ := h
  refine ⟨(s:ℤ)*z,?_,?_⟩
  · rw [SCrit.dot_sc,←mul_sub]
    apply (mul_dvd_mul_left (q:ℤ) (Int.natCast_dvd_natCast.mpr d)).trans
    rw [Nat.cast_mul,mul_left_comm]
    exact mul_dvd_mul_left _ g
  rw [abs_mul,mul_pow,sc_sz,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left k (pow_nonneg (abs_nonneg (s:ℤ)) 3)]

omit [NeZero q] in
theorem Close.cancel (hs : 0 < s)
    (h : Close C q (s*B) X ((s:ℤ) • V)) : Close C q B X V := by
  obtain ⟨z,⟨f,g⟩,k⟩ := h
  rw [SCrit.dot_sc,Nat.cast_mul] at g
  have j : z = (s:ℤ)*(dot V X-(q:ℤ)*B*f) := by linear_combination -g
  refine ⟨dot V X-(q:ℤ)*B*f,⟨f,by ring⟩,?_⟩
  rw [j,abs_mul,mul_pow,sc_sz,mul_pow] at k
  apply le_of_mul_le_mul_left _ (pow_pos (by positivity : 0 < |(s:ℤ)|) 3)
  linarith only [k]

omit [NeZero q] in
theorem Faces.all (h : Faces n C L X) (d : q ∣ L) (p : 0 < q)
    (db : B ∣ q) (v : Touch n B X V) : Close C q B X V := by
  obtain ⟨s,e⟩ := db
  rw [mul_comm] at e
  have g := h q d _ (v.up (dvd_of_eq e))
  exact Close.cancel (s:=s) (Nat.pos_of_dvd_of_pos (by rw [e];exact dvd_mul_right _ _) p)
    (by rw [←e];exact g)

#print axioms Faces.all
#print axioms Close.up

end
end ThreeCubesResearch.LF

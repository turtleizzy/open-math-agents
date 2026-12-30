import Dec30QCReturnBox

/-! Compatible prime-power congruences for vectors, their gradients and their dot products. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Near (p i : ℕ) (A P : Vec) := ∀ j, A j ≡ P j [ZMOD (p:ℤ)^i]

theorem Near.of_dvd (e : ∀ j, (p:ℤ)^i ∣ A j-P j) : Near p i A P :=
  fun j => (Int.modEq_iff_dvd.mpr (e j)).symm

theorem Near.dvd (e : Near p i A P) (j : Fin 3) : (p:ℤ)^i ∣ A j-P j := (e j).symm.dvd

theorem Near.symm (e : Near p i A P) : Near p i P A := fun j => (e j).symm
theorem Near.trans (e : Near p i A P) (h : Near p i P W) : Near p i A W :=
  fun j => (e j).trans (h j)

theorem Near.scale (e : Near p i A P) (x : ℤ) : Near p i (x • A) (x • P) :=
  fun j => (e j).mul_left x

theorem Near.down (e : Near p i A P) (s : j ≤ i) : Near p j A P :=
  fun k => (e k).of_dvd (pow_dvd_pow _ s)

theorem Near.grad (e : Near p i A P) : Near p i (Grad A) (Grad P) :=
  fun j => (e j).pow 2

theorem Near.dot (e : Near p i A P) (V : Vec) : dot V A ≡ dot V P [ZMOD (p:ℤ)^i] :=
  (((e 0).mul_left _).add ((e 1).mul_left _)).add ((e 2).mul_left _)

theorem Near.polar (e : Near p i A P) (V : Vec) : polar V A ≡ polar V P [ZMOD (p:ℤ)^i] :=
  e.grad.dot V

theorem Near.cube (e : Near p i A P) : cube A ≡ cube P [ZMOD (p:ℤ)^i] :=
  (((e 0).pow 3).add ((e 1).pow 3)).add ((e 2).pow 3)

theorem Near.cross (e : Near p i A P) (V : Vec) : Near p i (cross V A) (cross V P) := by
  intro r
  have g (j k : Fin 3) := ((e k).mul_left (V j)).sub ((e j).mul_left (V k))
  fin_cases r
  · exact g 1 2
  · exact g 2 0
  · exact g 0 1

def atDepth (T : ℕ → Vec) (p h : ℕ) := T (p^h)

theorem deeper (row : Row n T) (hp : p.Prime) (s : i ≤ j) :
    Near p i (atDepth T p j) (atDepth T p i) := by
  apply Near.of_dvd
  intro k
  rw [← Nat.cast_pow]
  exact row.compatible _ _ (pow_pos hp.pos _) (pow_pos hp.pos _) (pow_dvd_pow _ s) k

theorem level (row : Row n T) (hp : p.Prime) (i : ℕ) :
    cube (atDepth T p i) ≡ n [ZMOD (p:ℤ)^i] := by
  rw [← Nat.cast_pow]
  exact (Int.modEq_iff_dvd.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
    (row.precise _ (pow_pos hp.pos i)))).symm

#print axioms Near.polar
#print axioms Near.cross
#print axioms deeper
#print axioms level

end
end Return

end ThreeCubesResearch.QC

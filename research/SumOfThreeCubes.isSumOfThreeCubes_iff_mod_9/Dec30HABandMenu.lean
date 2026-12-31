import Dec30HABandIntegral

/-! The general signed theorem is equivalent to a finite list with a single center, a rare-exception bound for the best hit and individual subquadratic hits on progressions. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

namespace Band

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}
open Port
variable {R G N H s u h : ℕ} {w z' : ℤ}

variable {P : ℕ → ℕ → Vec} {F : ℕ → Vec → ℤ}


def Shared (n : ℤ) (P : ℕ → ℕ → Vec) (m : ℕ) :=
  ∃ (D : ℤ) (A : Vec) (M : ℕ), D ≠ 0 ∧ 0 < M ∧ ∀ i < m,
    Row n (P i) ∧ ∀ r : ℕ, Seven.anchored D A (P i) (1+M*r)

def Menu (n : ℤ) (m : ℕ) :=
  ∃ P, Shared n P m ∧ Covers n P m (Torus.scale m) ∧ ∀ i < m, Mild n (P i)

theorem recover (s : 0 < m) (a : Menu n m) : IsSumOfThreeCubes n := by
  by_cases h : ∃ z : ℤ, z^3=n
  · obtain ⟨z,rfl⟩ := h
    exact ⟨z,0,0,by simp⟩
  push Not at h
  obtain ⟨P,⟨D,A,M,nz,mp,w⟩,cov,v⟩ := a
  have f (i) (u : i < m) := RootBarrier.of_progression (w i u).1 mp (w i u).2
  have g := integral f nz h s v cov
  obtain ⟨x,hx⟩ := g 0
  obtain ⟨y,hy⟩ := g 1
  obtain ⟨z,hz⟩ := g 2
  refine ⟨x,y,z,mul_left_cancel₀ (pow_ne_zero 3 nz) ?_⟩
  have e := (f 0 s).level
  rw [cube,hx,hy,hz] at e
  linear_combination -e

theorem unbounded (mp : 0 < M) (bp : 0 < B) (c : ℤ) :
    c < (((1+M*c.natAbs)*B:ℕ):ℤ)^2 := by
  have a := Nat.le_mul_of_pos_left c.natAbs mp
  have b := Nat.le_mul_of_pos_right (1+M*c.natAbs) bp
  have h : c < (((1+M*c.natAbs)*B:ℕ):ℤ) := by omega
  exact h.trans_le (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ (1+M*c.natAbs)*B))
    (by decide))

theorem trivial_row (val : cube V=n) : Row n (fun _ => V) :=
  ⟨fun _ _ _ _ _ i => by simp,fun _ _ => by simp [val]⟩

theorem mild_const (val : cube V=n) : Mild n (fun _ => V) := by
  intro B M bp mp C _
  exact ⟨_,V,⟨fun _ => by simp,by simp [val]⟩,unbounded mp bp _⟩

theorem same_const (val : cube V=n) (m : ℕ) : Shared n (fun _ _ => V) m := by
  exact ⟨1,V,1,by decide,by decide,fun _ _ => ⟨trivial_row val,fun _ _ => by simp⟩⟩

theorem full_const (val : cube V=n) (s : 0 < m) (R : ℕ) :
    Covers n (fun _ _ => V) m R := by
  let C := 1+(sz V^(18*R)).natAbs
  have cp : 0 < C := by omega
  refine ⟨C,cp,fun _ => ⟨∅,by simp,?_⟩⟩
  intro q p _ _
  refine ⟨0,s,V,⟨fun _ => by simp,by simp [val]⟩,?_⟩
  have b : sz V^(18*R) ≤ (C:ℤ) := by omega
  apply b.trans
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast p))

theorem menu_iff (n : ℤ) (s : 0 < m) : Menu n m ↔ IsSumOfThreeCubes n := by
  refine ⟨recover s,?_⟩
  rintro ⟨x,y,z,e⟩
  have val : cube ![x,y,z] = n := e.symm
  exact ⟨_,same_const val m,full_const val s _,fun _ _ => mild_const val⟩

theorem signed :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
      ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → ∃ m : ℕ, 0 < m ∧ Menu n m := by
  constructor
  · exact fun f n h => ⟨1,by decide,(menu_iff n (by decide : 0 < 1)).mpr ((f n).mpr h)⟩
  intro f n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun h => ?_⟩
  obtain ⟨m,p,a⟩ := f n h
  exact recover p a

#print axioms menu_iff
#print axioms signed

end Band

end
end ThreeCubesResearch.HA

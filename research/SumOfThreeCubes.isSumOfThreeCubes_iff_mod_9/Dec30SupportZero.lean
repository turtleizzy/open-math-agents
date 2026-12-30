import Dec30SupportSilent

/-! The cube equation recovers the discrepancy also at a zero coordinate. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {i : Fin 3}

theorem zero_neighborhood (f : Fixed n D A E T) (hp : p.Prime)
    (z : A 0=0) (l : Agrees D A T p 1) (r : Agrees D A T p 2) :
    Agrees D A T p 0 := by
  intro h
  let q := p^(h*3)
  have pe : q=(p^h)^3 := pow_mul ..
  have qp := pow_pos hp.pos (h*3)
  have j : (q:ℤ)∣cube (T q)-n :=
    (dvd_pow_self _ (by decide : 2≠0)).trans (f.row.precise q qp)
  have c (i : Fin 3) (a : Agrees D A T p i) :
      (q:ℤ)∣A i^3-(D*T q i)^3 :=
    Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr (a (h*3))).pow 3)
  obtain ⟨x,u⟩ := c 1 l
  obtain ⟨y,v⟩ := c 2 r
  obtain ⟨w,e⟩ := j
  have d := f.level
  unfold cube at e d
  have g : (↑(p^h:ℕ):ℤ)^3∣(A 0-D*T q 0)^3 := by
    rw [←Nat.cast_pow,←pe]
    refine ⟨-(D^3*w+x+y),?_⟩
    rw [z] at d ⊢
    linear_combination d-u-v-D^3*e
  have k := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp g
  by_contra t
  have s : p^h∣q := by rw [pe];exact dvd_pow_self _ (by decide)
  exact differs_above f hp qp s t k

theorem zero_neighbors (f : Fixed n D A E T) (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (z : A 0=0) : A 1≠0 ∧ A 2≠0 := by
  have c := no_zero f hn nd
  change cube A*(cube A-A 1^3)*(cube A-A 2^3)≠0 at c
  constructor <;> intro a <;> apply c <;> simp [cube,z,a]

theorem agreement (f : Fixed n D A E T) (hp : p.Prime)
    (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n) (h : ∀ i, Silent D A T p i) (i : Fin 3) :
    Agrees D A T p i := by
  by_cases k : A i=0
  · have t := f.turn i 1 Nat.one_pos
    have a : turn i A 0=0 := by simp [turn,k]
    obtain ⟨x,y⟩ := zero_neighbors t nd hn a
    have g := zero_neighborhood t hp a (actual t hp (h (i+1)) x) (actual t hp (h (i+2)) y)
    simpa only [turn,Agrees,add_zero] using g
  · exact actual f hp (h i) k

#print axioms zero_neighborhood
#print axioms agreement

end ThreeCubesResearch.Support

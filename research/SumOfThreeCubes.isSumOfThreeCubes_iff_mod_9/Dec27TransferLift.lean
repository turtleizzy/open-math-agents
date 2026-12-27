import Dec27TransferVary
import Dec27TransferSplit

/-! Lifting a local factor to an integral Eisenstein number with controlled prime support. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {b m g : ℤ} {P M : ℕ} {A B C : Eis}

theorem Rel.divide (hg : g≠0) (h : Rel (g*m) A ((g:Eis)*B)) :
    ∃ T : Eis, A=(g:Eis)*T ∧ Rel m T B := by
  have x : A.re ≡ g*B.re [ZMOD g*m] := by simpa using h.1
  have y : A.im ≡ g*B.im [ZMOD g*m] := by simpa using h.2
  obtain ⟨r,hr⟩ := (x.of_mul_right m).dvd_iff.mpr (dvd_mul_right g _)
  obtain ⟨s,hs⟩ := (y.of_mul_right m).dvd_iff.mpr (dvd_mul_right g _)
  rw [hr] at x
  rw [hs] at y
  exact ⟨⟨r,s⟩,by ext <;> simp [hr,hs],Int.ModEq.mul_left_cancel' hg x,
    Int.ModEq.mul_left_cancel' hg y⟩

theorem support (r : Range b P M) (h : Free P C.norm)
    {x y : ℤ} (e : D b ⟨x,y⟩ B=(g:Eis)*C)
    (avoidance : ∀ p : ℕ, p.Prime → P<p → (p:ℤ)∣(-27*bad b B y)*B.norm →
      ¬ (p:ℤ) ∣ (D b ⟨x,y⟩ B).norm) : Good b P C.norm := by
  have hl := r.seven
  refine ⟨norm_pos (by intro h0;apply h 2 Nat.prime_two (by omega);simp [h0]),?_⟩
  intro p hp d
  have gt : P<p := lt_of_not_ge (fun le => h p hp le d)
  have d' : (p:ℤ)∣(D b ⟨x,y⟩ B).norm := by
    rw [e,map_mul]
    exact dvd_mul_of_dvd_right d _
  have nd : ¬ (p:ℤ)∣(-27*bad b B y)*B.norm := fun pd => avoidance p hp gt pd d'
  have sp : p%3=1 := by
    have hh : ¬3∣p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      omega
    have hn : p%3≠2 := fun hi =>
      nd (dvd_mul_of_dvd_left (bad_inert hp (by omega) hi d') _)
    omega
  exact ⟨gt,sp,r.large gt,root_of_split hp sp (fun h => nd (dvd_mul_of_dvd_right h _)) d'⟩

theorem lift_good (r : Range b P M) (hg : g=1 ∨ g=3) (h : Free P C.norm)
    (he : Rel (g*M) (D b A B) ((g:Eis)*C)) :
    ∃ T : Eis, Good b P T.norm ∧ Rel M T C ∧ ∃ A' B' : Eis, D b A' B'=(g:Eis)*T := by
  have hg' : 0<g := by omega
  have hm : 0<g*M := mul_pos hg' (by exact_mod_cast r.pos)
  obtain ⟨B',hB,hB'⟩ := lift_B B _ hm
  obtain ⟨y,hy,hn⟩ := lift_y b B' A.im _ hm
  obtain ⟨x,hx,hh⟩ := lift_x r hg A.re y B' _ (mul_ne_zero
    (mul_ne_zero (by decide : (-27:ℤ)≠0) hn) hB')
  have ha : Rel (g*M) ⟨x,y⟩ A := ⟨hx,hy⟩
  obtain ⟨T,e,ht⟩ := Rel.divide hg'.ne' ((ha.D hB b).trans he)
  exact ⟨T,support r (h.congr r ht.norm) e hh,ht,⟨x,y⟩,B',e⟩

#print axioms lift_good

end ThreeCubesResearch.ResidualTransfer

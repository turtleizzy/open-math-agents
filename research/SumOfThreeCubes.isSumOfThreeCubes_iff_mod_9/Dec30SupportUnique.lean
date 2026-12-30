import Dec30SupportTest
import Dec30AxesTarget

/-! A noncube row below the seven-fifths growth threshold has at most one active prime. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {a : ℕ}

theorem obstruct (f : Fixed n D A E T) (w : Primes p ℓ)
    (s : Slow a b T) (rate : 5*a<2*b) (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (x : A 0≠0) (u : ¬Agrees D A T p 0) (r : ¬Agrees D A T ℓ 0) : False := by
  have pe := active_in_step f w.left ⟨0,u⟩
  have le := active_in_step f w.right ⟨0,r⟩
  obtain ⟨M,m,j⟩ := Support.bound f w u r
  obtain ⟨N,t⟩ := tangent_plane f (freeze f s rate)
  have d := dilate f (A 0*M)
  have pb : 0< b := by omega
  apply no_grid d w _ pb
  apply tests_of_cut d pe le (freeze d s rate) pb (N:=N+1)
  intro B k z
  have bp : 0< B := by omega
  obtain ⟨v,h⟩ := j B z (multipleAt E B) (by unfold multipleAt;positivity) (dvd_mul_left _ _)
  obtain ⟨a,c⟩ := t B (by omega)
  exact cut_scaled f (no_zero f hn nd) a c h x m.ne'

theorem unique_active (f : Fixed n D A E T)
    (s : Slow a b T) (rate : 5*a<2*b) (nd : D≠0) (hn : ∀ y : ℤ, y^3≠n)
    (hp : p.Prime) (hl : ℓ.Prime) (u : Active D A T p) (r : Active D A T ℓ) : p=ℓ := by
  by_contra bad
  obtain ⟨i,x,y,z⟩ := both f hp hl nd hn s rate u r
  have v := f.turn i 1 Nat.one_pos
  have t : Slow a b (fun q => turn i (T q)) := by
    obtain ⟨C,N,j⟩ := s
    exact ⟨C,N,fun q e => (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (j q e)⟩
  apply obstruct v ⟨hp,hl,bad⟩ t rate nd hn
  · simpa only [turn,add_zero] using x
  · simpa only [Agrees,turn,add_zero] using y
  · simpa only [Agrees,turn,add_zero] using z

#print axioms obstruct
#print axioms unique_active

end ThreeCubesResearch.Support

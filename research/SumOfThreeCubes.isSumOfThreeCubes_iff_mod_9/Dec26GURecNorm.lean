import Dec26GURecFactor

/-! Descending the two pure cubic orders along the same recurrence. -/
namespace ThreeCubesResearch.GURec.State
open NormGrid

variable {p : State ℤ}

theorem Strong.root (h : p.Strong) : p.y∣p.a+p.x^3 := by
  have c := h.last.of_mul_right_right
  have he := h.valid
  unfold Valid at he
  exact c.dvd_of_dvd_mul_left ⟨p.l*p.x-p.y^2,by linear_combination -he⟩

theorem lower_factor (h : p.Strong)
    (v : Factor (p.next.a*p.next.b) p.next.x (-p.next.y)) :
    Factor p.a p.y (-p.x) := by
  obtain ⟨U,hn,k,hk⟩ := v
  obtain ⟨r,hr⟩ := h.root
  let V : Vec ℤ := ⟨U.r,p.a*p.b^2*U.t,p.b*U.s⟩
  refine ⟨V,?_,⟨k+p.l*U.s+(p.l*(p.b*p.x^2-p.next.y)-p.b^2*p.x*r)*U.t,?_⟩⟩
  · dsimp [V,N,next] at hn ⊢
    linear_combination hn
  · dsimp [V,ev,next] at hk ⊢
    linear_combination hk-p.b^2*p.x*U.t*hr

theorem next_pos (ha : 0<p.a) (hb : 4≤p.b) :
    0<p.next.a ∧ 4≤p.next.b := by
  have h := mul_pos ha (show 0<p.b by omega)
  exact ⟨h,hb.trans (le_mul_of_one_le_left (by omega) (show 1≤p.a*p.b by omega))⟩

theorem Strong.nz (h : p.Strong) (ha : 0<p.a) (hb : 4≤p.b) : p.y≠0 := by
  intro hy
  have d : p.a*p.b∣p.y := by simp [hy]
  have hu := h.last.symm.isUnit_of_dvd d
  have h1 := le_mul_of_one_le_left (show 0≤p.b by omega) (show 1≤p.a by omega)
  rcases Int.isUnit_iff.mp hu with e|e <;> omega

def Lift (p : State ℤ) := Factor p.a p.y (-p.x) ∧ Factor (p.a*p.b) p.x (-p.y)

theorem lower (ha : 0<p.a) (hb : 4≤p.b) (h : p.Strong) (g : p.next.Strong)
    (l : p.next.Lift) : p.Lift := by
  have hq := next_pos ha hb
  refine ⟨lower_factor h l.2,?_⟩
  have f : Factor (p.a*p.b) p.next.y (-p.y) := l.1
  exact f.other (g.nz hq.1 hq.2) (by linear_combination -h.valid.exchange)

theorem lift_path (ha : 0<p.a) (hb : 4≤p.b) {e : ℤ} (he : e=1 ∨ e= -1) {k : ℕ}
    (hx : (p.go k).x=e) (hy : (p.go k).y=e)
    (hh : ∀ j : ℕ, j ≤ k → (p.go j).Strong) : p.Lift := by
  induction k generalizing p with
  | zero =>
    change p.x=e at hx
    change p.y=e at hy
    exact ⟨Factor.unit _ _ (hy.symm ▸ he),Factor.unit _ _ (hx.symm ▸ he)⟩
  | succ k ih =>
    have hq := next_pos ha hb
    apply lower ha hb (hh 0 (by omega)) (hh 1 (by omega))
    rw [go_shift] at hx hy
    apply ih hq.1 hq.2 hx hy
    intro j hj
    rw [←go_shift]
    exact hh _ (by omega)

#print axioms lift_path
end ThreeCubesResearch.GURec.State

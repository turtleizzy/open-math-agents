import Dec30VTReverse

/-! A clear point can be recovered from arbitrarily long initial stretches of nontrivial classes. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid

set_option maxHeartbeats 1800000

variable {n A B C D : ℤ} {P : Test} {L : ℕ}

def Reject (s : Seed n P) (L : ℕ) := ∀ j : ℕ, j≤L → ¬Clear s j

theorem delay {s : Seed n P} (h : Found s) (L : ℕ) :
    ∃ u : Seed n P, Reject u L ∧ Fast u := by
  obtain ⟨j,y⟩ := h
  obtain ⟨a,M,w,_,g⟩ := run s (L+1) (j+1)
  refine ⟨back s (a+L),?_,(fast_iff _).mpr ?_⟩
  · intro i l v
    have t := (back_clear s (a+L) i (a+(L-i)) (by omega)).mp v
    exact g 0 (L-i) (by omega) (by simpa using t)
  exact ⟨a+L-j,(back_clear s (a+L) _ j (by omega)).mpr y⟩

theorem prepare_start (hn : n≠0) (r : Stable P) (g : Mixed n A B C D) (p : P A B C D) :
    ∃ s : Seed n P, s.a=A ∧ s.b=B ∧ s.c=C ∧ s.d=D := by
  obtain ⟨u,v,hu,hv,e⟩ := g.frame
  obtain ⟨M,hm,m⟩ := r.neighborhood p
  let K := M*(2*D)
  have dn := g.dn
  have kn : K≠0 := by unfold K; positivity
  have l := ell_ne u v hu hv
  have dp : 0< discr u v := mul_pos hv l
  have y : 2*ell u v*v*(n*K)≠0 := by positivity
  obtain ⟨U,V,h,iu,iv,big⟩ := NX.Toric.unit hu.ne hv.ne' rfl dp y (le_refl (0:ℤ))
  refine ⟨⟨A,B,C,D,u,v,K,U,V,hn,g,hu,hv,e,kn,?_,h,iu,iv,abs_pos.mp big⟩,rfl,rfl,rfl,rfl⟩
  intro a b c d ha hb hc hd
  have dk : M ∣ K := dvd_mul_right _ _
  refine ⟨m a b c d (dk.trans ha) (dk.trans hb) (dk.trans hc) (dk.trans hd),?_⟩
  rintro rfl
  have dd : 2*D ∣ D := by
    simpa using (dvd_mul_left (2*D) M).trans hd
  obtain ⟨j,hj⟩ := dd
  have f : (1:ℤ)=2*j := by
    apply mul_left_cancel₀ dn
    linear_combination hj
  omega

def Change (n : ℤ) (L : ℕ) :=
  ∃ s : Seed n (Full (3*n)), Reject s L ∧ Fast s

theorem change_of_mixed (hn : n≠0) (g : Mixed n A B C D)
    (a : Cube A) (b : Cube B) (c : Cube C) (L : ℕ) : Change n L := by
  have z : Stable (Full (3*n)) := by
    rw [←scale_one]
    exact scaled_stable (dvd_mul_right _ _) (by omega) 1
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  obtain ⟨t,rfl⟩ := c
  obtain ⟨i,j,l⟩ := g.row.nz g.dn
  have yn : y≠0 := by intro h;rw [h] at j;simp at j
  obtain ⟨s,a,b,_,_⟩ := prepare_start hn z g
    ⟨⟨i,Local.exact_cube _ _⟩,⟨j,Local.exact_cube _ _⟩,l,Local.exact_cube _ _⟩
  apply delay (s:=s) _ L
  refine ⟨0,(x:ℚ)/y,?_⟩
  rw [(start s).1,(start s).2.1,a,b]
  push_cast
  field_simp

theorem Change.solve (h : Change n L) : ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨s,_,b⟩ := h
  exact Found.solve s ((fast_iff s).mp b)

#print axioms delay
#print axioms change_of_mixed
#print axioms Change.solve

end ThreeCubesResearch.VT.Index

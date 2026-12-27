import Dec27IDShiftClasses

/-! Every eligible point has integral Pell motions of infinitely many squareclasses.
The motion does not force the resulting norm to be a unit. -/
namespace ThreeCubesResearch.IDShift
open NormGrid
variable {n x y z : ℤ} {A U V : Vec ℤ}

def motion (n x y z : ℤ) (A V : Vec ℤ) : Prop :=
  ∀ M : ℤ, M≠0 → ∀ H : ℤ, ∃ h u : ℤ, M∣h ∧ M∣u ∧ H< |h| ∧
    (x+n*h)^3+(y+u)^3+(z-u)^3=n*N n (rootMove n A V h)

def discriminant (n x y z : ℤ) (A V : Vec ℤ) :=
  disc n (mul n A (adj n V)).t x y z

def rich (n x y z : ℤ) (A : Vec ℤ) : Prop :=
  ∀ (H : ℤ) (S : Finset ℤ), (∀ c ∈ S, c≠0) →
    ∃ V, N n V=1 ∧ max H 0<discriminant n x y z A V ∧
      ¬IsSquare (discriminant n x y z A V) ∧
      (∀ c ∈ S, ¬IsSquare (c*discriminant n x y z A V)) ∧ motion n x y z A V

theorem inverse_twice (hu : N n U=1) : adj n (adj n U)=U := by
  rw [adj_twice,hu]
  simp [sc]

theorem twisted_norm (hu : N n U=1) (A : Vec ℤ) (h : ℤ) :
    N n (rootMove n A (adj n U) h) =
    N n ⟨(mul n A U).r,(mul n A U).s,(mul n A U).t+h⟩ := by
  have e := rooted (adj_unit hu) A h
  rw [inverse_twice hu] at e
  have f := congrArg (N n) e
  rw [NormGrid.norm_mul,hu,mul_one] at f
  simpa only [rootMove,base,mul_zero,mul_one,add_zero] using f

theorem unlimited (hn : ReciprocalPlane.Noncube n) (hp : x^3+y^3+z^3=n*N n A)
    (hx0 : x≠0) (hs : 0<(y+z)*(x^3+y^3+z^3)) : rich n x y z A := by
  classical
  intro H S hS
  let θ := Real.nthRoot 3 n
  have hx : θ^3=(n:ℝ) := Real.pow_nthRoot _ (.inr (by decide))
  obtain ⟨U,hu,he⟩ := real_unit hn hx
  have hS' : ∀ c ∈ insert 1 S, c≠0 := by
    intro c h
    rcases Finset.mem_insert.mp h with rfl|h
    · decide
    · exact hS _ h
  rw [hp] at hs
  obtain ⟨k,i,-,hD,hL,hc⟩ := (rotDisc_escape hn hx hu he hx0 hs (max H 0) _ hS').exists
  let m := k+2*i
  let W := power n U m
  let B := rotate n A U m
  have hw : N n W=1 := power_unit hu m
  have hd : discriminant n x y z A (adj n W)=rotDisc n x y z A U m := by
    rw [discriminant,inverse_twice hw]
    rfl
  have h1 : ¬IsSquare (rotDisc n x y z A U m) := by simpa using hc 1 (Finset.mem_insert_self ..)
  refine ⟨_,adj_unit hw,hd.symm ▸ hD,hd.symm ▸ h1,?_,?_⟩
  · intro c h;rw [hd];exact hc _ (Finset.mem_insert_of_mem h)
  intro M hm R
  have hB : valid n B.r B.s B.t x y z := by
    change x^3+y^3+z^3=n*N n (rotate n A U m)
    rw [rotate_norm hu,hp]
  have h0 : n≠0 := by simpa using hn 0
  rw [marker_eq] at hL
  obtain ⟨h,u,h1,h2,h3,h4⟩ := pell_step hB h0 (lt_of_le_of_lt (le_max_right ..) hD)
    h1 (Or.inl hL) hm R
  refine ⟨h,u,h1,h2,h3,?_⟩
  rw [twisted_norm hw]
  exact h4

private theorem factor_nonneg (a b : ℤ) : 0≤a^2-a*b+b^2 := by
  nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

theorem choose_pair (h : x^3+y^3+z^3≠0) :
    0<(y+z)*(x^3+y^3+z^3) ∨ 0<(z+x)*(x^3+y^3+z^3) ∨ 0<(x+y)*(x^3+y^3+z^3) := by
  by_contra! w
  nlinarith [mul_nonpos_of_nonpos_of_nonneg w.1 (factor_nonneg y z),
    mul_nonpos_of_nonpos_of_nonneg w.2.1 (factor_nonneg z x),
    mul_nonpos_of_nonpos_of_nonneg w.2.2 (factor_nonneg x y),
    sq_pos_of_ne_zero h]

theorem unlimited_hard (hn : ReciprocalPlane.Noncube n) (hh : hard n)
    (hp : x^3+y^3+z^3=n*N n A) (hu : N n A%9=1) :
    rich n x y z A ∨ rich n y z x A ∨ rich n z x y A := by
  have hp' : y^3+z^3+x^3=n*N n A := by linear_combination hp
  have hp'' : z^3+x^3+y^3=n*N n A := by linear_combination hp
  have nz : x^3+y^3+z^3≠0 := by
    rw [hp]
    exact mul_ne_zero (by simpa using hn 0) (by intro h;rw [h] at hu;norm_num at hu)
  have coord {a b c : ℤ} (h : a^3+b^3+c^3=n*N n A) : a≠0 := by
    intro e
    exact (same hh (r:=A.r) (s:=A.s) (t:=A.t) hu (x:=a) (y:=b) (z:=c) h).1 (e.symm ▸ dvd_zero 3)
  rcases choose_pair nz with h|h|h
  · exact Or.inl (unlimited hn hp (coord hp) h)
  · exact Or.inr (Or.inl (unlimited hn hp' (coord hp') (by rwa [hp',←hp])))
  · exact Or.inr (Or.inr (unlimited hn hp'' (coord hp'') (by rwa [hp'',←hp])))

#print axioms unlimited
#print axioms unlimited_hard
end ThreeCubesResearch.IDShift

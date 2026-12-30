import Dec30VTPrefix

/-! Force a genuinely nontrivial class at any chosen displacement in a Pell walk. -/
namespace ThreeCubesResearch.VT.Index

open WT NX.Toric Monitor PellGrid

set_option maxHeartbeats 1850000

variable {n : ℤ} {P : Test} {s : Seed n P} {p B a M j : ℕ}

theorem two_nc : CubeDetect.Noncube 2 := by
  intro x h
  have e : x.num^3=2 := by simpa using congrArg Rat.num h
  have t := (show Odd 3 by decide).strictMono_pow (R:=ℤ)
  rcases le_or_gt x.num 1 with l|l
  · have := t.monotone l
    omega
  have := t.monotone (by omega : (2:ℤ)≤x.num)
  omega

def Outside (s : Seed n P) (p j : ℕ) :=
  ∀ A B C D : ℤ, Mixed n A B C D →
    (X n s.u s.v C:ZMod p)=(s.walk j).1 → (Y s.v A B:ZMod p)=(s.walk j).2 →
    ¬Trivial A B

theorem Outside.add (h : Outside s p a) (w : s.Period p M) (i : M∣j) :
    Outside s p (a+j) := by
  intro A B C D g x y
  exact h A B C D g (x.trans (w a j i).1) (y.trans (w a j i).2)

theorem Outside.excludes (h : Outside s p j) : ¬Trivial (point s j).a (point s j).b :=
  h _ _ _ _ (point s j).mixed (by rw [(point s j).x]) (by rw [(point s j).y])

section
variable [hp : Fact p.Prime] {r : ZMod p} (g : s.Split p r)

theorem mark {x y : ZMod p} (xn : x≠0) (yn : y≠0)
    (h : g.x*g.arg j-g.y=2*x^3) (i : g.arg j-1=y^3)
    (z : ∀ t : ZMod p, t^3≠(2:ℤ)) : Outside s p j := by
  intro A B C D m l v u
  obtain ⟨q,_,w,eq,_,ew⟩ := m.row.ratio m.dn m.pr u
  obtain ⟨f,_,b⟩ := g.coordinates m.row.level l v
  rw [h,eq] at f
  rw [h,i,ew] at b
  push_cast at f b
  have d := sub_ne_zero.mpr g.different
  have a := g.level
  have k := g.nonzero j
  have fn : g.part (g.arg j)≠0 := by unfold Seed.Split.part;positivity
  have l := g.good.two
  have wn : (w:ZMod p)≠0 := by
    intro o
    rw [o,zero_pow (by decide : 3≠0)] at b
    exact (by positivity : g.part (g.arg j)*(2*x^3)*y^3≠0) b.symm
  apply z ((q:ZMod p)*y/(w*x))
  push_cast
  rw [div_pow,mul_pow,mul_pow,f,b]
  field_simp

include g in
theorem select_outside (d : 3 ∣ p-1) (z : ∀ t : ZMod p, t^3≠(2:ℤ))
    (k : 0<M)
    (w : ∀ j : ℕ, j ∣ p-1 → s.lambda r ^ j=1 → (3000*M)^2*p< j^2)
    (a : ℕ) : ∃ j : ℕ, Outside s p (a+M*j) := by
  obtain ⟨e,_,n,q,h⟩ := g.stride k w
  have b := g.good.two
  have t := paint_of_size d n q
  obtain ⟨u,x,y,un,xn,yn,l,i⟩ := t (g.x/2) (g.y/2) (g.arg a) 1
    (div_ne_zero g.xn b) (div_ne_zero g.yn b) (g.nonzero a) one_ne_zero
    (fun e => g.different ((div_left_inj' b).mp e))
  obtain ⟨j,rj⟩ := h u un
  have r : g.arg (a+M*j)=u^e*g.arg a := by unfold Seed.Split.arg;rw [rj,pow_add];ring
  refine ⟨j,mark g xn yn ?_ ?_ z⟩
  · rw [r]
    field_simp at l
    linear_combination l
  rw [r]
  simpa using i

end

theorem outside (s : Seed n P) (k : 0<M) (a : ℕ) :
    ∃ p j : ℕ, 1<p ∧ s.Period p (p-1) ∧ Outside s p (a+M*j) := by
  let B := M+bound s
  obtain ⟨p,w,l⟩ := Monitor.extend B 2
  let : Fact p.Prime := ⟨w.1⟩
  obtain ⟨i,x,y,d,r,q,g⟩ := w.long (s:=s) (Nat.le_add_left _ _)
  obtain ⟨u⟩ := s.split i x y q
  have b : M∣B.factorial := Nat.dvd_factorial k (Nat.le_add_right _ _)
  obtain ⟨t,h⟩ := b
  obtain ⟨j,z⟩ := select_outside u d (l two_nc) (Nat.factorial_pos B) g a
  rw [h,mul_assoc] at z
  exact ⟨p,t*j,w.1.one_lt,u.full_period,z⟩

#print axioms outside

end ThreeCubesResearch.VT.Index

import Dec30VTSigned

/-! Force a chosen rational cube class to fail at a new prime of a fixed Pell conic. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric Monitor PellGrid

set_option maxHeartbeats 1850000

variable {n A B C m : ℤ} {P : Test} {s : Seed n P} {p B' a M j : ℕ} {z : ℚ}

def representative (z : ℚ) : ℤ := if z.num=0 then 1 else z.num*(z.den:ℤ)^2

theorem representative_ne (z : ℚ) : representative z≠0 := by
  have v : (z.den:ℤ)≠0 := by exact_mod_cast z.den_ne_zero
  unfold representative
  split
  · decide
  exact mul_ne_zero (by assumption) (pow_ne_zero _ v)

theorem assigned_trivial (h : Assigned A C z) (v : A≠0) : Trivial A (C*representative z) := by
  obtain ⟨x,i⟩ := h
  rw [←z.num_div_den] at i
  have q : z.num≠0 := by
    intro y
    simp [y] at i
    exact v i
  refine ⟨x/z.den,?_⟩
  rw [i,representative,if_neg q]
  push_cast
  field_simp

theorem trivial_cube (h : Trivial A B) : Cube (A*B^2) := by
  obtain ⟨x,i⟩ := h
  have t : ((A*B^2:ℤ):ℚ)=(x*B)^3 := by push_cast;rw [i];ring
  exact ⟨(x*B).num,by simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num t⟩

def Tag (s : Seed n P) (z : ℚ) (p j : ℕ) :=
  ∀ A B C D : ℤ, Mixed n A B C D →
    (X n s.u s.v C:ZMod p)=(s.walk j).1 → (Y s.v A B:ZMod p)=(s.walk j).2 →
    ¬Assigned A C z

theorem Tag.add (h : Tag s z p a) (w : s.Period p M) (i : M∣j) :
    Tag s z p (a+j) := by
  intro A B C D g x y
  exact h A B C D g (x.trans (w a j i).1) (y.trans (w a j i).2)

theorem Tag.excludes (h : Tag s z p j) : ¬Assigned (point s j).a (point s j).c z :=
  h _ _ _ _ (point s j).mixed (by rw [(point s j).x]) (by rw [(point s j).y])

section
variable [hp : Fact p.Prime]

theorem asymmetric {x y : ZMod p} (xn : x≠0) (bn : (B:ZMod p)≠0)
    (h : (A:ZMod p)*y^3=B*2*x^3) (nc : ∀ t : ZMod p, t^3≠(2:ℤ)) :
    ¬Trivial A B := by
  intro a
  obtain ⟨t,l⟩ := trivial_cube a
  have i := congrArg (Int.cast (R:=ZMod p)) l
  push_cast at i
  apply nc ((t:ZMod p)*y/(B*x))
  push_cast
  rw [div_pow,mul_pow,mul_pow,←i]
  field_simp
  linear_combination h

variable {r : ZMod p} (g : s.Split p r)

theorem tag {x y : ZMod p} (xn : x≠0) (yn : y≠0) (mn : (representative z:ZMod p)≠0)
    (h : g.x*g.arg j-g.y=2*representative z*x^3) (i : g.arg j-1=y^3)
    (nc : ∀ t : ZMod p, t^3≠(2:ℤ)) : Tag s z p j := by
  intro A B C D m l v u
  obtain ⟨f,_,b⟩ := g.coordinates m.row.level l v
  rw [h] at f
  rw [h,i] at b
  have d := sub_ne_zero.mpr g.different
  have a := g.level
  have k := g.nonzero j
  have fn : g.part (g.arg j)≠0 := by unfold Seed.Split.part;positivity
  have t := g.good.two
  apply asymmetric (y:=y) xn _ _ nc (assigned_trivial u (m.row.nz m.dn).1)
  · rw [Int.cast_mul,b]
    positivity
  rw [f,Int.cast_mul,b]
  ring

include g in
theorem select_tag (d : 3 ∣ p-1) (nc : ∀ t : ZMod p, t^3≠(2:ℤ))
    (mn : (representative z:ZMod p)≠0) (k : 0<M)
    (w : ∀ j : ℕ, j ∣ p-1 → s.lambda r ^ j=1 → (3000*M)^2*p< j^2)
    (a : ℕ) : ∃ j : ℕ, Tag s z p (a+M*j) := by
  obtain ⟨e,_,n,q,h⟩ := g.stride k w
  have b := mul_ne_zero g.good.two mn
  have t := paint_of_size d n q
  obtain ⟨u,x,y,un,xn,yn,l,i⟩ := t (g.x/(2*representative z)) (g.y/(2*representative z))
    (g.arg a) 1 (div_ne_zero g.xn b) (div_ne_zero g.yn b) (g.nonzero a) one_ne_zero
    (fun e => g.different ((div_left_inj' b).mp e))
  obtain ⟨j,rj⟩ := h u un
  have r : g.arg (a+M*j)=u^e*g.arg a := by unfold Seed.Split.arg;rw [rj,pow_add];ring
  refine ⟨j,tag g xn yn mn ?_ ?_ nc⟩
  · rw [r]
    have l' := congrArg (fun a => (2*representative z:ZMod p)*a) l
    rw [mul_sub,←mul_assoc, mul_div_cancel₀ _ b, mul_div_cancel₀ _ b,one_mul] at l'
    exact l'
  rw [r]
  simpa using i

end

theorem exclude (s : Seed n P) (k : 0<M) (a : ℕ) (z : ℚ) :
    ∃ p j : ℕ, 1<p ∧ s.Period p (p-1) ∧ Tag s z p (a+M*j) := by
  let B := M+bound s+(representative z).natAbs
  obtain ⟨p,w,l⟩ := Monitor.extend B 2
  let : Fact p.Prime := ⟨w.1⟩
  obtain ⟨i,x,y,d,r,q,g⟩ := w.long (s:=s) (by unfold B;omega)
  obtain ⟨u⟩ := s.split i x y q
  have b : M∣B.factorial := Nat.dvd_factorial k (by unfold B;omega)
  obtain ⟨t,h⟩ := b
  have mn := PellGrid.away (p:=p) (representative_ne z) (by have := w.2.1;unfold B at this;omega)
  obtain ⟨j,z⟩ := select_tag u d (l two_nc) mn (Nat.factorial_pos B) g a
  rw [h,mul_assoc] at z
  exact ⟨p,t*j,w.1.one_lt,u.full_period,z⟩

#print axioms exclude

end ThreeCubesResearch.VT.Index

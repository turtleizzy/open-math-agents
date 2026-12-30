import Dec30QCLocalPigeon

/-! A single exact relation forces the short-observation inequality eventually at every depth. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open Filter SumOfThreeCubes RootBarrier

set_option exponentiation.threshold 710000 in
theorem log_cost (g : Guard n T p (j/8)) : (j:ℤ)^700000 ≤ (p:ℤ)^(j/8*2) := by
  have y := g.huge
  have h : j ≤ (j/8)^2 := by
    have x : j ≤ 8*(j/8+1) := by omega
    nlinarith
  have k : (j:ℤ) ≤ (↑(j/8:ℕ):ℤ)^2 := by exact_mod_cast h
  apply (pow_le_pow_left₀ (by positivity) k _).trans
  rw [pow_mul,pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) g.log 2

set_option exponentiation.threshold 710000 in
theorem small (g : Guard n T p (j/8)) (b : Box p h W) (s : 100*h+1000 ≤ j)
    (k : Fit p h n) (x : W ≠ 0) (u : (p:ℤ)^j ∣ polar W (atDepth T p j)) :
    ∃ v, Thin T p j v ∧ dot W v=0 := by
  obtain ⟨i,z⟩ := exists_coord x
  obtain ⟨V,y,q,r,e⟩ := short_partner g.prime j i (atDepth T p j)
  have l := cross_track u e
  have t := l.parallel (level g.window.row g.prime j)
  have f := (b.cross r).scale k
  have d := smul_ne_zero g.nn (axis_change i z q y)
  have m := sz_pos d
  refine ⟨_,⟨by omega,d,t,?_⟩,by rw [MeshContact.dot_scale,vanishing,mul_zero]⟩
  apply (mul_le_mul (log_cost g) (pow_le_pow_left₀ m.le f.size 3)
    (by positivity) (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by exact_mod_cast g.prime.one_lt.le) (by omega)

theorem supply (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T)
    (nc : ∀ z : ℤ, z^3 ≠ n) (d : ¬ Free T p) :
    ∃ W : Vec, W ≠ 0 ∧ ∀ᶠ j in atTop, ∃ v, Thin T p j v ∧ dot W v=0 := by
  unfold Free at d
  push Not at d
  obtain ⟨W,x,u⟩ := d
  obtain ⟨b,k⟩ := eventually_atTop.1 (guards row hp s nc)
  let h := n.natAbs+(sz W).natAbs
  refine ⟨W,x,?_⟩
  filter_upwards [eventually_ge_atTop (8*b+100*h+1000)] with j r
  exact small (k (j/8) (by omega)) ((Local.bound hp W).mono
    (by unfold h;omega : (sz W).natAbs ≤ h)) (by omega) ((fit hp n).mono (by unfold h;omega)) x (u j)

theorem relation_collapse (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T)
    (nc : ∀ z : ℤ, z^3 ≠ n) (d : ¬ Free T p) : Collapse T p := by
  obtain ⟨W,_,h⟩ := supply row hp s nc d
  filter_upwards [h] with j m
  obtain ⟨v,y,_⟩ := m
  exact ⟨v,y.nz,y.line,y.tiny⟩

theorem relation_rational (row : Row n T) (hp : p.Prime) (s : Slow 1 3 T)
    (nc : ∀ z : ℤ, z^3 ≠ n) (d : ¬ Free T p) : Rotor.RationalAt T p := by
  by_contra e
  obtain ⟨W,x,h⟩ := supply row hp s nc d
  obtain ⟨a,k⟩ := eventually_atTop.1 ((guards row hp s nc).and h)
  have u (j : ℕ) (l : a ≤ j) := (k j l).2
  choose! B t v using u
  exact Walk.false (show Walk n T p a B from
    ⟨e,fun j l => (k j l).1,t,Or.inr ⟨W,x,v⟩⟩)

#print axioms relation_collapse
#print axioms relation_rational

end
end Local

end ThreeCubesResearch.QC

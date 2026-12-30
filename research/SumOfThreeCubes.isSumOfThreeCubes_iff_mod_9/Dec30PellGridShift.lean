import Dec30PellGridStride

/-! At a long prime, each arithmetic progression of exponents admits every prescribed unit multiplier. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed.Split
variable {p e M : ℕ} [Fact p.Prime] {s : Seed n P} {r : ZMod p} (g : s.Split p r)

theorem color_at (z : ZMod p) (sn : z≠0) {t : ℤ} (tn : (t:ZMod p)≠0) (h : Paint p e) (de : 3 ∣ e) :
    ∃ u : ZMod p, u≠0 ∧ g.Pair t (u^e*z) := by
  let d : ZMod p := (t:ZMod p)*n/((g.x-g.y)^2*z)
  have ds := sub_ne_zero.mpr g.different
  have nn := g.level
  have dn : d≠0 := by unfold d;positivity
  obtain ⟨u,a,b,un,an,bn,w,i⟩ := h g.x g.y z d g.xn g.yn sn dn g.different
  obtain ⟨j,rfl⟩ := de
  refine ⟨u,un,a/b,d*b^2/u^j,by positivity,by positivity,?_,?_⟩
  · rw [w,i]
    field_simp
  rw [i]
  have h1 : (t:ZMod p)*g.part (u^(3*j)*z)=d/u^(3*j) := by
    unfold part d
    field_simp
  rw [h1,mul_comm 3 j,pow_mul]
  field_simp

include g in
theorem shift (k : 0< M) (d : 3 ∣ p-1)
    (w : ∀ j : ℕ, j ∣ p-1 → s.lambda r ^ j=1 → (3000*M)^2*p< j^2)
    (a : ℕ) {t : ℤ} (tn : (t:ZMod p)≠0) :
    ∃ j : ℕ, s.Hit p t (a+M*j) := by
  obtain ⟨e,he,n,q,h⟩ := g.stride k w
  obtain ⟨x,xn,b⟩ := g.color_at _ (g.nonzero a) tn (paint_of_size d n q) he
  obtain ⟨j,i⟩ := h x xn
  refine ⟨j,Pair.hit (g:=g) ?_⟩
  rw [show g.arg (a+M*j)=x^e*g.arg a by unfold arg; rw [i,pow_add];ring]
  exact b

#print axioms shift
end Seed.Split

namespace Seed
variable {p M : ℕ} {s : Seed n P}

theorem Long.all_shifts (k : 0< M) (h : s.Long (3000*M) p) :
    s.Period p (p-1) ∧
    ∀ a : ℕ, ∀ t : ℤ, (t:ZMod p)≠0 → ∃ j : ℕ, s.Hit p t (a+M*j) := by
  obtain ⟨g,n,i,d,r,b,w⟩ := h
  let : Fact p.Prime := ⟨g.prime⟩
  obtain ⟨u⟩ := s.split g n i b
  exact ⟨u.full_period,fun a _ t => u.shift k d w a t⟩

#print axioms Long.all_shifts
end Seed

end ThreeCubesResearch.PellGrid

import Dec30PellGridOrbit

/-! Two nonzero binomials in the same prescribed cubic class suffice at a split prime. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

def Paint (p e : ℕ) : Prop :=
  ∀ x y z d : ZMod p, x≠0 → y≠0 → z≠0 → d≠0 → x≠y →
    ∃ u a b : ZMod p, u≠0 ∧ a≠0 ∧ b≠0 ∧
      x*(u^e*z)-y=d*a^3 ∧ u^e*z-1=d*b^3

namespace Seed.Split
variable {p e l M : ℕ} [Fact p.Prime] {s : Seed n P} {r : ZMod p} (g : s.Split p r)

theorem color {t : ℤ} (tn : (t:ZMod p)≠0) (h : Paint p e) (de : 3 ∣ e) :
    ∃ u : ZMod p, u≠0 ∧ g.Pair t (u^e*g.start) := by
  let d : ZMod p := (t:ZMod p)*n/((g.x-g.y)^2*g.start)
  have ds := sub_ne_zero.mpr g.different
  have sn := g.sn
  have nn := g.level
  have dn : d≠0 := by unfold d;positivity
  obtain ⟨u,a,b,un,an,bn,w,i⟩ := h g.x g.y g.start d g.xn g.yn sn dn g.different
  obtain ⟨j,rfl⟩ := de
  refine ⟨u,un,a/b,d*b^2/u^j,by positivity,by positivity,?_,?_⟩
  · rw [w,i]
    field_simp
  rw [i]
  have h1 : (t:ZMod p)*g.part (u^(3*j)*g.start)=d/u^(3*j) := by
    unfold part d
    field_simp
  rw [h1,mul_comm 3 j,pow_mul]
  field_simp

include g in
theorem visit {t : ℤ} (tn : (t:ZMod p)≠0) (h : Paint p e) (de : 3 ∣ e)
    (hl : Nat.Prime l) (prod : e*l=p-1) (ex : s.lambda r^e≠1) (cop : Nat.Coprime l M) :
    ∃ j : ℕ, s.Hit p t (M*j) :=
  g.select hl prod ex cop (g.color tn h de)

#print axioms color
#print axioms visit
end Seed.Split

end ThreeCubesResearch.PellGrid

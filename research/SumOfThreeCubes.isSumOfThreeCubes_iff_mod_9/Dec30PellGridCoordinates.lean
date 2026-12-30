import Dec30PellGridSplit

/-! Express all three reduced entries by one multiplicative orbit parameter. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed.Split
variable {p : ℕ} [Fact p.Prime] {s : Seed n P} {r : ZMod p} (g : s.Split p r)

def arg (k : ℕ) : ZMod p := (s.lambda r)^k*g.start
def part (z : ZMod p) : ZMod p := n/((g.x-g.y)^2*z)

theorem nonzero (k : ℕ) : g.arg k≠0 := by
  have nz : s.lambda r≠0 := left_ne_zero_of_mul ((s.inverse _ g.rr).symm ▸ one_ne_zero)
  exact mul_ne_zero (pow_ne_zero _ nz) g.sn

theorem values (k : ℕ) :
    value r (s.walk k) = 2*(s.v:ZMod p)^3*n*g.x*g.arg k ∧
    value (-r) (s.walk k)*g.arg k = 2*(s.v:ZMod p)^3*n*g.y := by
  unfold arg
  rw [s.spin _ g.rr,s.spin (-r) (by simpa using g.rr),g.first]
  have a := congrArg (fun z => z^k) (s.inverse r g.rr)
  simp only [mul_pow,one_pow] at a
  exact ⟨by ring, by linear_combination g.second+value (-r) (s.walk 0)*g.start*a⟩

theorem coordinates {k : ℕ} {a b c : ℤ} (h : a+b+c=n)
    (i : (X n s.u s.v c:ZMod p)=(s.walk k).1)
    (j : (Y s.v a b:ZMod p)=(s.walk k).2) :
    let z := g.arg k
    let f := g.part z
    (a:ZMod p)=f*(g.x*z-g.y)^2 ∧ (b:ZMod p)=f*(g.x*g.y)*(z-1)^2 ∧
    (c:ZMod p)=f*(g.x*z-g.y)*(z-1) := by
  have u : (g.x-g.y)^2*g.arg k*g.part (g.arg k)=(n:ZMod p) :=
    mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr g.different)) (g.nonzero k))
  obtain ⟨w,h1,h2⟩ := split_identity g.es g.l g.e u
  have base : (a:ZMod p)+b+c=n := by simpa using congrArg (fun x : ℤ => (x:ZMod p)) h
  have e (t : ZMod p) : line (n:ZMod p) s.v (ell s.u s.v) t a b c=value t (s.walk k) := by
    unfold line value
    rw [← i,← j]
    simp [X,Y]
  refine unique g.good.vp g.good.lp (mul_ne_zero g.good.two g.rn) base w ?_ ?_
  · exact (e r).trans ((g.values k).1.trans h1.symm)
  apply mul_right_cancel₀ (g.nonzero k)
  rw [e,(g.values k).2,h2]

#print axioms coordinates
end Seed.Split

end ThreeCubesResearch.PellGrid

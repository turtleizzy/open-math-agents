import Dec30LBReserve

/-! Two independent short vectors from the two stated approximation hypotheses. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}


/-- A finite approximation input in dimension two away from finitely many primes. -/
def Planar : Prop :=
  ∀ E H : ℕ, 0 < E → 0 < H → ∃ N : ℕ, 0 < N ∧ N.Coprime E ∧ Test N H

theorem Planar.find (h : Planar) (m : 0 < M) (sp : s.Prime) (sm : s.Coprime M)
    (rp : r.Prime) (d : 0 < D) (c : 0 < C) :
    ∃ N : ℕ, r.Coprime N ∧ Input N M D s C := by
  have ps := sp.pos
  have pr := rp.pos
  have cg := Nat.factorial_pos (6*C)
  have v : 0 < factor D s C := by unfold factor; positivity
  obtain ⟨N,p,f,t⟩ := h (M*s*r*(6*C).factorial) _ (by positivity) v
  simp only [Nat.coprime_mul_iff_right] at f
  exact ⟨N,f.1.2.symm,sp.one_lt,sm,p,f.1.1.2,f.1.1.1,
    fun _ u w => f.2.of_dvd_right (Nat.dvd_factorial u w),v,t⟩

/-- Arbitrarily small second minima with any prescribed depth at an irrational prime. -/
theorem second (h : Planar) (e : Sparks M s P) (f : Profile M P)
    (sp : s.Prime) (sm : s.Coprime M) (a : active P s) (d : 0 < D) (k : ℕ) :
    ∃ Q : ℕ, s^k ∣ Q ∧ 0 < Q ∧ Q.Coprime M ∧ Two P D Q := by
  have m := f.pos
  have ps := sp.pos
  obtain ⟨r,t,pr⟩ := Nat.exists_infinite_primes (M*s+1)
  have rp := pr.pos
  have rf : r.Coprime (M*s) :=
    pr.coprime_iff_not_dvd.mpr fun l => (Nat.le_of_dvd (by positivity) l).not_gt t
  obtain ⟨rm,rs⟩ := Nat.coprime_mul_iff_right.mp rf
  have pa : 0 < factor D s r := by unfold factor; positivity
  have c : 0 < expense D s r := by unfold expense frameCost; positivity
  obtain ⟨N,rn,g⟩ := h.find m sp sm pr d c
  obtain ⟨q,W,l,u⟩ := prepared e f sp sm a pa pr rn (Nat.mul_pos rp g.pos)
    (rm.mul_left g.mfree) (rs.symm.mul_right g.sfree.symm) k
  obtain ⟨Q,b,w⟩ := paired f u d pa g
  exact ⟨Q,l.trans b,w⟩

#print axioms second

end
end ThreeCubesResearch.LB

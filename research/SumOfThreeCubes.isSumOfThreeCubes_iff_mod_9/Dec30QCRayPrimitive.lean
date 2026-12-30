import Dec30QCRayBody

/-! Choosing a denominator with coprime linear coefficients and avoiding any fixed set of primes. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n c D : ℤ} {M : ℕ} {A : Vec}

def Branch.primitive (b : Branch n c) := IsCoprime (b.D*b.E) (b.U*b.C)

theorem coeff_cop {s u v x y w z : ℤ} (f : IsCoprime D (z*u))
    (l : s*(1+v*w)*x + z*u*y = w) : IsCoprime (D*(1+v*w)) u := by
  have hd : IsCoprime D u := f.of_mul_right_right
  apply hd.mul_left
  exact ⟨1-v*s*x,-v*z*y,by linear_combination -v*l⟩

theorem Initial.make (g : Initial n c M D A) (hn : n ≠ 0) :
    ∃ b : Branch n c, b.primitive ∧ IsCoprime (M:ℤ) b.delta := by
  obtain ⟨p,hp⟩ := g.prime
  have ns : mark A ≠ 0 := fun e => (g.mark_wall hp).1 (by rw [e,Int.cast_zero])
  have na : A 2 ≠ 0 := fun e => (g.good p hp).2.2.2.2 2 (by rw [e,Int.cast_zero])
  have nd : D ≠ 0 := by have := g.size;omega
  have z : special n D A ≠ 0 := by unfold special;unfold mark at ns;positivity
  obtain ⟨m,large,dv,cp⟩ := g.specialize (special n D A).natAbs
  obtain ⟨du,de,dc,rk⟩ := rich_mark n c D m A z large
  let U := richDen n c m
  let B := richPt (K0 n c m)
  obtain ⟨v,hv⟩ := dvd_trans dv du
  obtain ⟨e,he⟩ := dvd_trans dv de
  obtain ⟨C,hc⟩ := dc (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dv)
  let E := 1+(M*e)*wall A
  have hE : polar A B = mark A*E := by unfold E B;linear_combination he
  let b : Branch n c :=
    ⟨A,B,D,U,mark A,E,C,M*wall A*v,ns,rich_den_ne n c (by omega),g.level,rich_level _ _ _,
      hE,hc,by unfold U;linear_combination hv,rk⟩
  refine ⟨b,?_,?_⟩
  · obtain ⟨x,y,f⟩ := wall_eq n c m A
    have hG : guardVal A n c m=(n*c*(m:ℤ)^2*mark A)*(U*C) := by
      rw [guard_eq,hc]
      unfold U
      ring
    rw [hG] at cp f
    change polar A B*x+_= _ at f
    rw [hE] at f
    exact coeff_cop cp f
  apply co_move (show IsCoprime (M:ℤ) (D^3) from g.cp.pow_right)
  change D^3 ≡ (D*E)^3 - c*(richDen n c m*C)^3 [ZMOD (M:ℤ)]
  rw [←ZMod.intCast_eq_intCast_iff,hv]
  simp [E]

theorem primitive_branch (hn : GoodTarget n) (nc : c ≠ 0) (hm : 0 < M) :
    ∃ b : Branch n c, b.primitive ∧ b.delta ≠ 0 ∧ IsCoprime (M:ℤ) b.delta := by
  obtain ⟨D,A,g⟩ := initial hn nc (show 0 < 2*M by positivity)
  obtain ⟨b,pr,hb⟩ := g.make hn.1
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  exact ⟨b,pr,fun e => gt_unit (show 1 < (2:ℤ).natAbs by decide) hb.of_mul_left_left
    (e ▸ dvd_zero _),hb.of_mul_left_right⟩

#print axioms primitive_branch

end Kit

end ThreeCubesResearch.QC

import Dec30QCKitRich
import UniformPrimeDenominatorTheorem

/-! Cubic field points having denominator norms coprime to any prescribed integer. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

def GoodTarget (n : ℤ) := n ≠ 0 ∧ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])

theorem gt_unit {m a : ℤ} (h : 1 < m.natAbs) (e : IsCoprime m a) : ¬m ∣ a := by
  intro d
  obtain ⟨u,v,w⟩ := e
  have k : m ∣ 1 := w ▸ dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right d _)
  have z := Int.natAbs_dvd_natAbs.mpr k
  simp at z
  omega

theorem rational {n : ℤ} (hn : GoodTarget n) (M : ℕ) (hm : 0 < M) :
    ∃ (D : ℤ) (A : Vec), D ≠ 0 ∧ IsCoprime (M:ℤ) D ∧ cube A = n*D^3 ∧
      A 2 ≠ 0 ∧ A 0+A 1 ≠ 0 := by
  obtain ⟨D,A,b,c,h,u⟩ :=
    UniformPrimeProgressions.finite_avoidance hn.1 hn.2 M hm.ne'
  refine ⟨D,A,by omega,c,h,?_,?_⟩
  · intro e
    exact gt_unit b (u 2) (e ▸ dvd_zero _)
  intro e
  have z : A 2^3 = n*D^3 := by
    linear_combination h - (A 0^2 - A 0*A 1 + A 1^2)*e
  exact gt_unit b (show IsCoprime D (A 2^3) from (u 2).pow_right)
    (by rw [z];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)

theorem choose_aux {n : ℤ} (hn : GoodTarget n) (c : ℤ) (M : ℕ) (hm : 0 < M) :
    ∃ b : Branch n c, IsCoprime (M:ℤ) b.delta := by
  obtain ⟨D,A,hd,cp,hit,ha,hs⟩ := rational hn M hm
  obtain ⟨B,U,hU,on,⟨V,hv⟩,⟨E,he⟩,⟨C,hc⟩,rk⟩ :=
    special_root (c:=c) hn.1 hm hd ha hs
  let b : Branch n c := ⟨A,B,D,U,A 0+A 1,1+M*E,C,M*V,hs,hU,hit,on,
    by linear_combination he,hc,by linear_combination hv,rk⟩
  refine ⟨b,co_move (show IsCoprime (M:ℤ) (D^3) from cp.pow_right) ?_⟩
  change D^3 ≡ (D*(1+M*E))^3 - c*(U*C)^3 [ZMOD (M:ℤ)]
  rw [←ZMod.intCast_eq_intCast_iff,hv]
  simp

theorem choose_branch {n : ℤ} (hn : GoodTarget n) (c : ℤ) (M : ℕ) (hm : 0 < M) :
    ∃ b : Branch n c, b.delta ≠ 0 ∧ IsCoprime (M:ℤ) b.delta := by
  obtain ⟨b,hb⟩ := choose_aux hn c (2*M) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  refine ⟨b,fun e => gt_unit (show 1 < (2:ℤ).natAbs by decide) hb.of_mul_left_left
    (e ▸ dvd_zero _),hb.of_mul_left_right⟩

#print axioms choose_branch

end Kit

end ThreeCubesResearch.QC

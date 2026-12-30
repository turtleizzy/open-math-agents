import Dec30NXSelect

/-! Uniform coefficient for all powers of a fixed modulus. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE

set_option maxHeartbeats 2000000

namespace SplitShift
open Filter
variable {n g b l d M : ℤ}

theorem seeds_at (hn : n = b^3+g*l) (h : Tower n M g b l d) (k : ℕ) :
    ∃ t v a : ℤ, Seed n (12*M^k) g t v a := by
  obtain ⟨u,_,_,j,hd,hj,_⟩ := h k
  refine ⟨T g b u,C g b l u,D g b d u,hn.trans (invariant g b l d u).1.symm,?_⟩
  have hv : 12*M^k ∣ J12 g b l d u := hj ▸ mul_dvd_mul_left _ hd
  apply Int.modEq_iff_dvd.mpr
  rw [show 4*g+9*(D g b d u)^2*(T g b u)^2-(C g b l u)^2 = -J12 g b l d u by
    rw [displ]; ring]
  exact dvd_neg.mpr hv

theorem ample (hn : n ≠ 0) (hm : 0 < M) (hc : Allowed n M) :
    ∃ g : ℤ, |n| < g ∧ ∀ (k : ℕ) (σ Z : ℤ), σ^2 = 1 →
      ∃ B p T a v A J : ℤ, Z < B ∧ Marked n (M^k) g σ B p T a v A J := by
  obtain ⟨r,hr,g,b,l,d,gl,_,_,lv,twr,_⟩ := ((eventually_ge_atTop n.natAbs).and
    (towers hm hc true (L:=1) (U:=2) (by norm_num) (by norm_num))).exists
  have gr : (r:ℤ) < g := by
    rw [one_mul] at gl
    exact_mod_cast gl
  have ng : |n| < g := by
    rw [← Int.natCast_natAbs]
    exact lt_of_le_of_lt (by exact_mod_cast hr) gr
  have hg : 0 < g := lt_of_le_of_lt (abs_nonneg n) ng
  have hd : disc n g ≠ 0 := by
    have e := mul_self_lt_mul_self (abs_nonneg n) ng
    rw [← sq, sq_abs,← sq] at e
    have f : g^2 ≤ g^3 := by
      rw [show g^3 = g^2*g by ring]
      exact le_mul_of_one_le_right (sq_nonneg _) (by omega)
    unfold disc
    nlinarith only [e,f,sq_nonneg n]
  refine ⟨g,ng,fun k σ Z hs => ?_⟩
  obtain ⟨t,v,a,s⟩ := seeds_at lv twr k
  exact choose s hg hn hd (pow_pos hm k) hs Z

#print axioms ample
end SplitShift

end ThreeCubesResearch.NX

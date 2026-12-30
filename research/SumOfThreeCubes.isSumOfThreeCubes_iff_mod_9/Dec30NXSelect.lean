import Dec30NXWindow

/-! Build a row with the seed precision and bounds for both free integers. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift
variable {K B σ n g i u P M b l d : ℤ}

theorem Paired.select_parameter (h : Paired n g K B i u) (hk : 0 < K)
    (hb : 0 < B) (h₃ : 3 ∣ K) (co : IsCoprime B P)
    (hp : P*u ≡ -g*i [ZMOD B]) (b : ℤ) :
    ∃ T : ℤ, K*B^2 ≤ T ∧ T < 2*K*B^2 ∧ -T ≡ b [ZMOD K] ∧
      P*(-T) ≡ 2*g*i [ZMOD B^2] ∧ (-T)^3 ≡ -8*n [ZMOD B] ∧ IsCoprime B (3*(-T)) := by
  have ck := coprime_mod h.one isCoprime_one_right
  obtain ⟨w,hw⟩ := solve_linear (m:=B^2) co.pow_left (2*g*i)
  obtain ⟨T,lt',ut',ht,tw⟩ := window ck.pow_right hk (pow_pos hb 2)
    (by decide : (-1:ℤ)^2=1) b w
  rw [neg_one_mul] at ht tw
  have e : P*(-T) ≡ 2*g*i [ZMOD B^2] := by
    rw [mul_comm P]
    exact (tw.mul_right P).trans (Int.modEq_iff_dvd.mpr hw)
  have f : -T ≡ -2*u [ZMOD B] := by
    apply cancel co
    refine (e.of_dvd (dvd_pow_self B (by decide : 2≠0))).trans ?_
    convert (hp.mul_left (-2)).symm using 1 <;> ring
  have ee : (-T)^3 ≡ -8*n [ZMOD B] := by
    refine (f.pow 3).trans ?_
    convert h.cube.mul_left (-8) using 1
    ring
  have e8 : IsCoprime B (-8) := by
    rw [show (-8:ℤ) = -(2^3) by decide]
    exact h.two.pow_right.neg_right
  have cc : IsCoprime B ((-T)^3) := coprime_mod ee (e8.mul_right h.level)
  have cj := (coprime_factor cc.symm (dvd_pow_self _ (by decide : 3≠0))).symm
  exact ⟨T,lt',ut',ht,e,ee,(coprime_factor ck h₃).symm.mul_right cj⟩

def scale (g M : ℤ) := 3*g*(12*M)

structure Marked (n M g σ B p T a v A J : ℤ) : Prop where
  shift : SplitShift n g B (σ*p) (-T) a v A J
  hit : HitRow n M (x (-T) a v) (c B v) A J
  lowerP : scale g M * B ≤ p
  upperP : p < 2 * scale g M * B
  lowerT : scale g M * B^2 ≤ T
  upperT : T < 2 * scale g M * B^2

theorem choose (s : Seed n (12*M) g b l d) (hg : 0 < g) (hn : n ≠ 0)
    (hd : disc n g ≠ 0) (hM : 0 < M) (hs : σ^2=1) (Z : ℤ) :
    ∃ B p T a v A J : ℤ, Z < B ∧ Marked n M g σ B p T a v A J := by
  let K := scale g M
  have hk : 0 < K := by unfold K scale; positivity
  obtain ⟨B,i,u,hb,h⟩ := denominators hn hg hd hk.ne' (max Z 0)
  have bp : 0 < B := lt_of_le_of_lt (le_max_right _ _) hb
  obtain ⟨p,lp,up,hp,e,co⟩ := h.select_coefficient hk bp hs (b^2+3*g*d)
  obtain ⟨T,lT,uT,ht,f,j,ct⟩ := h.select_parameter hk bp
    (show 3 ∣ K from ⟨g*(12*M),by unfold K scale;ring⟩) co e b
  obtain ⟨a,v,lv,cp,cv⟩ := seed_coefficients s h.one ht hp
  obtain ⟨A,J,r⟩ := make lv cp h.coeff ct h.square f j
  have db := r.seed_displacement (h.one.of_dvd (show 12*M ∣ K from dvd_mul_left _ _)) cv
  have b₂ := h.one.of_dvd (show 2 ∣ K from ⟨18*g*M,by unfold K scale; ring⟩)
  exact ⟨B,p,T,a,v,A,J,lt_of_le_of_lt (le_max_left _ _) hb,r,r.row b₂ db,lp,up,lT,uT⟩

#print axioms Paired.select_parameter
#print axioms choose
end SplitShift

end ThreeCubesResearch.NX

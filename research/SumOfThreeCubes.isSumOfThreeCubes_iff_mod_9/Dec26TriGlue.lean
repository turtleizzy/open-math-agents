import Dec26LiftProject
import CubicPath
import Dec26TriReal

/-! Patching integral input vectors with separate modular tests. -/
namespace ThreeCubesResearch.TriLift
open NormGrid EisensteinResidual QuadraticAlgebra NormLift

def Test (n m : ℤ) (B : Vec Eis) : Prop :=
  (R n B).s ≡ 1 [ZMOD m] ∧ (R n B).t ≡ 0 [ZMOD m]

theorem glue {n m k : ℤ} (hc : IsCoprime m k) {P Q : Vec Eis}
    (hp : Test n m P) (hq : Test n k Q) :
    ∃ B : Vec Eis, Test n (m*k) B ∧
      (m:Eis) ∣ N (n:Eis) B-N (n:Eis) P ∧
      (k:Eis) ∣ N (n:Eis) B-N (n:Eis) Q := by
  obtain ⟨u,hu,eu⟩ := crt hc P.r.re Q.r.re
  obtain ⟨v,hv,ev⟩ := crt hc P.r.im Q.r.im
  obtain ⟨a,ha,ea⟩ := crt hc P.s.re Q.s.re
  obtain ⟨b,hb,eb⟩ := crt hc P.s.im Q.s.im
  obtain ⟨c,hh,ec⟩ := crt hc P.t.re Q.t.re
  obtain ⟨d,hd,ed⟩ := crt hc P.t.im Q.t.im
  let B : Vec Eis := ⟨pair u v,pair a b,pair c d⟩
  refine ⟨B,?_,norm_congr (scalar_congr hu hv) (scalar_congr ha hb) (scalar_congr hh hd),
    norm_congr (scalar_congr eu ev) (scalar_congr ea eb) (scalar_congr ec ed)⟩
  obtain ⟨h1,h2⟩ := hp
  obtain ⟨e1,e2⟩ := hq
  rw [(coefficient_form n P).1] at h1
  rw [(coefficient_form n P).2] at h2
  rw [(coefficient_form n Q).1] at e1
  rw [(coefficient_form n Q).2] at e2
  unfold Test
  rw [(coefficient_form n B).1,(coefficient_form n B).2]
  exact ⟨combine hc ((row_congr hu hv ha hb hh hd).symm.trans h1)
    ((row_congr eu ev ea eb ec ed).symm.trans e1),
    combine hc ((tail_congr hu hv ha hb hh hd).symm.trans h2)
    ((tail_congr eu ev ea eb ec ed).symm.trans e2)⟩

theorem free {m : ℤ} (hc : IsCoprime 3 m) (n : ℤ) : ∃ B, Test n m B := by
  obtain ⟨j,k,hk⟩ := hc
  let B : Vec Eis := ⟨pair (j*(1-2*n)) (j*(-1-n)),1,pair 0 1⟩
  refine ⟨B,?_⟩
  unfold Test
  rw [(coefficient_form n B).1,(coefficient_form n B).2]
  simp only [B,pair,re_one,im_one,row,bil,form,tail]
  constructor
  · refine Int.modEq_iff_dvd.mpr ⟨k*(1-n),?_⟩
    linear_combination (n-1)*hk
  · refine Int.modEq_iff_dvd.mpr ⟨-k,?_⟩
    linear_combination hk

theorem tests {n L P : ℤ} (h : Base n L P) (k : ℕ) :
    ∃ (B : Vec Eis) (s : ℤ), Test n (3^k) B ∧ N (n:Eis) B=(s:Eis) ∧ 3^k ∣ L*s-P := by
  obtain ⟨u,v,w,h1,h2,h3⟩ := real_three h k
  let B := liftE ⟨u,v,w⟩
  refine ⟨B,cub n u v w,⟨?_,?_⟩,?_,h3⟩
  · apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    convert h1 using 1
    simp [B,liftE,R,polar,lin]
  · apply Int.modEq_zero_iff_dvd.mpr
    convert h2 using 1
    simp [B,liftE,R,polar,quad]
  · simp [B,liftE,cub,N]

/-- The extra primes in the precision of the effective lift can be
supplied unconditionally when only a three-power residue is prescribed. -/
theorem outside {n L P : ℤ} (hn : n ≠ 0) (h : Base n L P) (k : ℕ) :
    ∃ B : Vec Eis, ∃ s : ℤ, Test n ((24*n*3^k)^2) B ∧
       ((3^k:ℤ):Eis) ∣ N (n:Eis) B-(s:Eis) ∧ 3^k ∣ L*s-P := by
  obtain ⟨j,t,ht,he⟩ := CubicPath.split_three (mul_ne_zero (by decide : (24:ℤ)≠0) hn)
  have hc : IsCoprime (3:ℤ) t := Int.prime_three.coprime_iff_not_dvd.mpr ht
  obtain ⟨U,s,hU,hs,hd⟩ := tests h ((j+k)*2)
  obtain ⟨V,hV⟩ := free (hc.pow_right (n:=2)) n
  obtain ⟨B,hB,e,_⟩ := glue (hc.pow_left.pow_right) hU hV
  rw [hs] at e
  have hl : (3:ℤ)^k ∣ 3^((j+k)*2) := pow_dvd_pow _ (by omega)
  have eq : (24*n*3^k)^2=3^((j+k)*2)*t^2 := by
    rw [he,pow_mul,pow_add]; ring
  rw [eq]
  exact ⟨B,s,hB,(map_dvd (Int.castRingHom Eis) hl).trans e,hl.trans hd⟩

#print axioms outside
#print axioms glue
#print axioms tests
end ThreeCubesResearch.TriLift

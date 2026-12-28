import Dec28SAMixed
import Dec28RelativeGrowth

/-! CRT progressions and unbounded reduced denominators at every nonzero level. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D a b r : ℤ} {U : Vec ℤ} {T : Eis}

theorem Branch.root (s : Branch n k C D a b U) : ∃ r : ℤ, a ∣ C+r^2 := by
  have cp := s.seed.coprime_scale (show a ∣ A n C D from ⟨b,s.product⟩)
  obtain ⟨m,l,e⟩ := cp
  let r := l*(k^3-4*n)
  have hr : k^3-4*n ≡ k*scaleTwo n*r [ZMOD a] :=
    Int.modEq_iff_dvd.mpr ⟨-m*(k^3-4*n),by unfold r; linear_combination (k^3-4*n)*e⟩
  have d : a ∣ (k*scaleTwo n)^2*(C+r^2) := by
    rw [show (k*scaleTwo n)^2*(C+r^2) = (k*scaleTwo n*r)^2+C*(k*scaleTwo n)^2 by ring]
    apply ((hr.pow 2).add_right (C*(k*scaleTwo n)^2)).dvd_iff.mp
    rw [s.seed.root_identity]
    exact dvd_mul_of_dvd_right s.part _
  exact ⟨r,((show IsCoprime a (k*scaleTwo n) from ⟨m,l,e⟩).pow_right).dvd_of_dvd_mul_left d⟩

theorem Branch.residue (s : Branch n k C D a b U) :
    ∃ t : ℤ, ∀ r : ℤ, t ≡ r [ZMOD D*A n C D] → Hit C D a b r := by
  obtain ⟨u,hu⟩ := s.root
  obtain ⟨v,hv⟩ := s.seed.data.root
  obtain ⟨z,hz,hb⟩ := NormLift.crt s.cop u 0
  obtain ⟨t,ht,ha⟩ := NormLift.crt s.seed.data.coprime_A v z
  refine ⟨t,?_⟩
  intro r he
  have ed := ht.trans (he.of_dvd (dvd_mul_right ..))
  have ea := ha.trans (he.of_dvd (dvd_mul_left ..))
  rw [s.product] at ea
  have eu := hz.trans (ea.of_dvd (dvd_mul_right ..))
  exact ⟨(((ed.pow 2).mul_left 3).add_left C).dvd_iff.mp hv,
    ((eu.pow 2).add_left C).dvd_iff.mp hu,
    (hb.trans (ea.of_dvd (dvd_mul_left ..))).dvd_iff.mp (dvd_zero _)⟩

theorem Branch.progression (s : Branch n k C D a b U) (localT : Local n C D 1 T) :
    ∃ j t : ℤ, 0 < j ∧ ∀ i : ℤ,
      Hit C D a b (j*i+t) ∧ ∃ Y d : ℤ, ∃ V : Eis, Row n C D (j*i+t) Y d T V U := by
  obtain ⟨q,hq⟩ := localT.root
  obtain ⟨l,hl,cl⟩ := localT.phase
  obtain ⟨z,hz⟩ := root_lift s.seed.square hq hl cl
  obtain ⟨r,hr⟩ := s.residue
  obtain ⟨t,ht,he⟩ := NormLift.crt localT.sep.of_mul_right_left z r
  let j := T.norm*(D*A n C D)
  refine ⟨j,t,mul_pos localT.pos (mul_pos s.seed.data.dpos s.seed.chart.bounds.2.2),?_⟩
  intro i
  have h : t ≡ j*i+t [ZMOD j] := Int.modEq_iff_dvd.mpr ⟨i,by ring⟩
  have hit := hr _ (he.trans (h.of_dvd (dvd_mul_left ..)))
  obtain ⟨Y,g,V,w⟩ := s.row hit
  have dv := hz _ (ht.trans (h.of_dvd (dvd_mul_right ..)))
  rw [w.factor,map_one,mul_one,← mul_assoc] at dv
  obtain ⟨d,hd⟩ := localT.more.2.dvd_of_dvd_mul_left dv
  exact ⟨hit,Y,d,V,w.transfer d hd⟩

theorem Normalized.large_denominator (s : Normalized n k C D U) :
    ∃ a b : ℤ, 1 < a ∧ k^6 ≤ 8*a ∧ A n C D = a*b ∧
      ∃ t : ℤ, ∀ r : ℤ, t ≡ r [ZMOD D*A n C D] →
        (∀ j : ℤ, A n C D ∣ j*r ↔ a ∣ j) ∧
          ∃ Y d : ℤ, ∃ V : Eis, Row n C D r Y d 1 V U := by
  obtain ⟨a,b,p⟩ := s.pieces
  have branch := p.branch s
  obtain ⟨t,ht⟩ := branch.residue
  exact ⟨a,b,p.large s,p.size,p.product s,t,
    fun r hr => ⟨branch.denominator (ht r hr),branch.row (ht r hr)⟩⟩

theorem large_chart (hn : n ≠ 0) (H : ℤ) :
    ∃ k C D : ℤ, ∃ U : Vec ℤ, H < k ∧ Normalized n k C D U := by
  obtain ⟨a,b,c,pa,h⟩ := Full.plain_progression hn 0
  obtain ⟨i,hi⟩ := (beyond (curve_growth a b c 1) (by decide)
    (by positivity) (max H (80*(|n| +2)))).exists
  let k := a*(i:ℤ)^2+b*i+c
  have hk : max H (80*(|n| +2)) < k := by simpa [curve,k] using hi
  obtain ⟨hH,big⟩ := max_lt_iff.mp hk
  have cp : IsCoprime (k^3-n) k := by
    obtain ⟨u,v,e⟩ := (h i).cop
    exact ⟨-v,u+v*k^2,by unfold k; linear_combination e⟩
  obtain ⟨C,D,U,s⟩ := Normalized.exists_of big (fun p hp hd => ((h i).support p hp hd).1) cp
  exact ⟨k,C,D,U,hH,s⟩

/-- No fixed multiple of r clears the denominator A for all integral rows.
Here exact closure is not assumed. -/
theorem unbounded_denominators (hn : n ≠ 0) (H : ℤ) :
    ∃ k C D a r Y d : ℤ, ∃ U : Vec ℤ, ∃ V : Eis,
      H < k ∧ H < a ∧ Normalized n k C D U ∧ Row n C D r Y d 1 V U ∧
        (∀ j : ℤ, A n C D ∣ j*r ↔ a ∣ j) := by
  obtain ⟨k,C,D,U,h,s⟩ := large_chart hn (max H (8*H))
  obtain ⟨a,b,_,ha,_,r,t⟩ := s.large_denominator
  obtain ⟨hd,Y,d,V,w⟩ := t r (Int.ModEq.refl _)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  have hs := pow_le_pow_right₀ (show 1 ≤ k from seed_pos s) (by decide : 1 ≤ 6)
  rw [pow_one] at hs
  exact ⟨k,C,D,a,r,Y,d,U,V,h₁,by linarith only [hs,ha,h₂],s,w,hd⟩

#print axioms Branch.root
#print axioms Branch.residue
#print axioms Branch.progression
#print axioms Normalized.large_denominator
#print axioms large_chart
#print axioms unbounded_denominators

end ThreeCubesResearch.CubicBalance.SkewAlgebra

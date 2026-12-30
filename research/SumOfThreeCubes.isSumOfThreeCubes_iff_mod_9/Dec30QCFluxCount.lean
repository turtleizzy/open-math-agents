import Dec30QCFluxMeasure

/-! A controlled integral Padé row exists after removing any common parameter power. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {T h : ℕ}

abbrev Boxes (d B : ℕ) := Vec (d+1) B × Vec d B

theorem count (hT : 24≤T) (hd : 0 < d)
    (hL : L≤d) (hh : 14*d^2≤h*(d+1-L)) :
    (2*(T^(6*d)*T^h)+1)^(d+L)<Fintype.card (Boxes d (T^h)) := by
  have ht : 0 < T := by omega
  have hg : 3≤T^d :=
    (show 3≤T by omega).trans (Nat.le_self_pow (by omega) T)
  have hw : 2*(T^(6*d)*T^h)+1 ≤ T^(7*d+h) := by
    have hpos : 0 < T^(6*d)*T^h := by positivity
    rw [show 7*d+h=d+(6*d+h) by omega,pow_add,pow_add]
    exact le_trans (by omega : _ ≤ 3*(T^(6*d)*T^h)) (Nat.mul_le_mul_right _ hg)
  have hr : h*(d+1-L)+h*L=h*(d+1) := by
    rw [← mul_add,Nat.sub_add_cancel (by omega)]
  have he : (7*d+h)*(d+L)≤h*(2*d+1) := by
    nlinarith [Nat.mul_le_mul_left d hL]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hw (d+L))
  rw [← pow_mul]
  apply lt_of_le_of_lt (Nat.pow_le_pow_right ht he)
  have hc : Fintype.card (Boxes d (T^h))=(T^h+1)^(2*d+1) := by
    simp only [Boxes,Vec,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [← pow_add,show d+1+d=2*d+1 by omega]
  rw [hc,pow_mul]
  exact Nat.pow_lt_pow_left (by omega) (by omega)


theorem row (g : Region l m a (T:ℚ)) (b : Branch l m a u v w)
    (hd : 0 < d) (hL : L≤d) (hl : 0 < L) (hh : 14*d^2≤h*(d+1-L)) :
    ∃ P Q, Row a u d L ((T:ℚ)^h) P Q := by
  have box := count (T:=T) (by exact_mod_cast g.big) hd hL hh
  let f : Boxes d (T^h) → Fin (d+L) → ℚ := fun z i =>
    PowerSeries.coeff i.val (val a (poly z.2)*u-val a (poly z.1))
  have hi (z : Boxes d (T^h)) (i : Fin (d+L)) : f z i∈ZQ := by
    have hA := scale_int g.scale
    exact integral_coeff
      (O.sub_mem (O.mul_mem ((poly_whole z.2).val_mem hA) b.int)
        ((poly_whole z.1).val_mem hA)) i.val
  have hs (z : Boxes d (T^h)) (i : Fin (d+L)) :
      |f z i| ≤ ((T^(6*d)*T^h:ℕ):ℚ) :=
    measurement_bound g b (poly_bound z.1) (poly_bound z.2) (by omega : i.val < 2*d)
  obtain ⟨z,t,hzt,he⟩ := pigeon f hi hs box
  let P := poly z.1-poly t.1
  let Q := poly z.2-poly t.2
  have dp : P.natDegree ≤ d := by
    apply le_trans (natDegree_sub_le _ _)
    have := poly_degree z.1 (by omega)
    have := poly_degree t.1 (by omega)
    omega
  have dq : Q.natDegree < d :=
    lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (poly_degree z.2 hd) (poly_degree t.2 hd))
  have ip : Whole P := by
    simpa only [P,sub_eq_add_neg] using (poly_whole z.1).add (poly_whole t.1).neg
  have iq : Whole Q := by
    simpa only [Q,sub_eq_add_neg] using (poly_whole z.2).add (poly_whole t.2).neg
  have tc : Touch a u (d+L) P Q := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    have hu := he ⟨i,hi⟩
    simp only [f,map_sub] at hu
    simp only [P,Q,map_sub,sub_mul]
    linear_combination hu
  have nq : Q≠0 := by
    intro hq
    have hp : P=0 := Touch.not_pure g.scale.nonzero
      (show Touch a u (d+L) P 0 by rw [← hq]; exact tc) (by omega)
    exact hzt (Prod.ext (poly_injective (sub_eq_zero.mp hp))
      (poly_injective (sub_eq_zero.mp hq)))
  exact ⟨P,Q,dp,dq,ip,iq,
    fun i => by simpa only [P,Nat.cast_pow] using diff_bound z.1 t.1 i,
    fun i => by simpa only [Q,Nat.cast_pow] using diff_bound z.2 t.2 i,
    tc,nq⟩

theorem ready (g : Region l m a (T:ℚ)) (b : Branch l m a u v w)
    (hd : 0 < d) (hL : L≤d) (hl : 0 < L) (hh : 14*d^2≤h*(d+1-L)) :
    ∃ e ≤ d, ∃ P Q, Row a u e L ((T:ℚ)^h) P Q ∧ Q.eval 0≠0 := by
  obtain ⟨_,_,s⟩ := row g b hd hL hl hh
  exact s.reduce g.scale.nonzero b.root_zero

#print axioms count
#print axioms row
#print axioms ready

end
end Flux

end ThreeCubesResearch.QC

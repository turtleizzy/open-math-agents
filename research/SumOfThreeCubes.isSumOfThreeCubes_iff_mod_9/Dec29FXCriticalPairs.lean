import Dec29FXCriticalTree

/-! Finite collision bound for the short-pair second moment of
Dec29FXCritical.md. Rows are primitive, with positive first coordinate. -/

namespace ThreeCubesResearch.FX.Critical
open Finset

abbrev Row := ℤ × ℤ

def area (p q : Row) := p.1*q.2-p.2*q.1
def ht (p : Row) := max p.1 |p.2|
def slot (p q : Row) : ℤ := if |p.2| ≤ p.1 then q.1 else q.2

structure InBox (p : Row) (Y : ℤ) : Prop where
  pos : 0 < p.1
  unit : IsCoprime p.1 p.2
  bound : ht p ≤ Y

variable {p q r : Row} {Y Q : ℤ}

theorem ht_pos (x : InBox p Y) : 0 < ht p := x.pos.trans_le (le_max_left ..)

theorem area_zero (x : InBox p Y) (y : InBox q Y) (e : area p q = 0) : p=q := by
  have h := sub_eq_zero.mp e
  have a : p.1 ∣ q.1 := x.unit.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_right ..)
  have b : q.1 ∣ p.1 := y.unit.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_left ..)
  have k := le_antisymm (Int.le_of_dvd y.pos a) (Int.le_of_dvd x.pos b)
  refine Prod.ext k ?_
  apply mul_left_cancel₀ x.pos.ne'
  rw [← k] at h
  linear_combination -h

theorem area_bound (x : InBox p Y) (y : InBox q Y) :
    |area p q| ≤ 2*ht p*Y := by
  have h1 := (max_le_iff.mp y.bound).1
  have h2 := (max_le_iff.mp y.bound).2
  have u := ht_pos x
  have v := y.pos
  calc
    _ ≤ |p.1*q.2|+|p.2*q.1| := abs_sub ..
    _ ≤ ht p*Y+ht p*Y := by
      rw [abs_mul,abs_mul,abs_of_pos x.pos,abs_of_pos y.pos]
      exact add_le_add (mul_le_mul (le_max_left ..) h2 (abs_nonneg _) u.le)
        (mul_le_mul (le_max_right ..) h1 v.le u.le)
    _ = _ := by ring

theorem slot_bound (p : Row) (y : InBox q Y) : |slot p q| ≤ Y := by
  unfold slot
  split
  · rw [abs_of_pos y.pos]
    exact (max_le_iff.mp y.bound).1
  · exact (max_le_iff.mp y.bound).2

theorem slot_inj (x : InBox p Y)
    (e : area p q=area p r)
    (s : (slot p q+Y)/ht p=(slot p r+Y)/ht p) : q=r := by
  have h : p.1*(q.2-r.2)=p.2*(q.1-r.1) := by
    unfold area at e
    linear_combination e
  have d : ht p ∣ (slot p q+Y)-(slot p r+Y) := by
    rw [add_sub_add_right_eq_sub]
    by_cases hp : |p.2| ≤ p.1
    · simp only [ht,max_eq_left hp,slot,if_pos hp]
      exact x.unit.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_right ..)
    · simp only [ht,max_eq_right (le_of_not_ge hp),slot,if_neg hp,abs_dvd]
      exact x.unit.symm.dvd_of_dvd_mul_left (by rw [h];exact dvd_mul_right ..)
  have z : (slot p q+Y)%ht p=(slot p r+Y)%ht p :=
    (Int.modEq_iff_dvd.mpr d).symm
  have a := Int.emod_add_mul_ediv (slot p q+Y) (ht p)
  have b := Int.emod_add_mul_ediv (slot p r+Y) (ht p)
  rw [s,z,b] at a
  have f : slot p q=slot p r := by omega
  unfold slot at f
  split at f
  · refine Prod.ext f ?_
    rw [f,sub_self,mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left x.pos.ne')
  · rename_i ne
    have p2 : p.2 ≠ 0 := fun h0 => ne (by rw [h0,abs_zero];exact x.pos.le)
    refine Prod.ext ?_ f
    rw [f,sub_self,mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left p2)

def code (p : Row) (Y Q : ℤ) (q : Row) : Row :=
  (area p q/Q,(slot p q+Y)/ht p)

theorem code_bound (x : InBox p Y) (y : InBox q Y) (qp : 0<Q)
    (d : Q ∣ area p q) (e : area p q ≠ 0) :
    code p Y Q q ∈ (Icc (-(2*ht p*Y/Q)) (2*ht p*Y/Q)).erase 0 ×ˢ Icc 0 (2*Y/ht p) := by
  have m := Int.ediv_mul_cancel d
  have h : |area p q/Q| ≤ 2*ht p*Y/Q := by
    apply (Int.le_ediv_iff_mul_le qp).mpr
    rw [← abs_of_pos qp,← abs_mul,abs_of_pos qp,m]
    exact area_bound x y
  have u := abs_le.mp (slot_bound p y)
  have v := ht_pos x
  refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,mem_Icc.mpr (abs_le.mp h)⟩,mem_Icc.mpr ⟨?_,?_⟩⟩
  · change area p q/Q ≠ 0
    intro a
    rw [a,zero_mul] at m
    exact e m.symm
  · exact Int.ediv_nonneg (by omega) v.le
  · apply (Int.le_ediv_iff_mul_le v).mpr
    exact (Int.ediv_mul_le _ v.ne').trans (by omega)

theorem count_nonzero (x : InBox p Y) (qp : 0<Q) (S : Finset Row)
    (good : ∀ q ∈ S, InBox q Y ∧ Q ∣ area p q ∧ area p q ≠ 0) :
    (S.card:ℤ)*Q ≤ 12*Y^2 := by
  let H := ht p
  let A := 2*H*Y/Q
  let B := 2*Y/H
  have hp : 0 < H := ht_pos x
  have hy : 0 < Y := hp.trans_le x.bound
  have ap : 0 ≤ A := Int.ediv_nonneg (by positivity) qp.le
  have bp : 0 ≤ B := Int.ediv_nonneg (by positivity) hp.le
  have h : S.card ≤ ((Icc (-A) A).erase 0 ×ˢ Icc 0 B).card := by
    apply card_le_card_of_injOn (code p Y Q)
    · exact fun q hq => code_bound x (good q hq).1 qp (good q hq).2.1 (good q hq).2.2
    · intro q hq r hr e
      have a : area p q/Q=area p r/Q := congrArg Prod.fst e
      have b : area p q=area p r := by
        rw [← Int.ediv_mul_cancel (good q hq).2.1,← Int.ediv_mul_cancel (good r hr).2.1,a]
      exact slot_inj x b (congrArg Prod.snd e)
  rw [card_product,card_erase_of_mem (mem_Icc.mpr (show -A≤0 ∧ 0≤A by omega)),
    Int.card_Icc,Int.card_Icc] at h
  have hh : (S.card:ℤ) ≤ 2*A*(B+1) := by
    have a : (((A+1- -A).toNat-1:ℕ):ℤ)=2*A := by omega
    have b : ((B+1-0).toNat:ℤ)=B+1 := by omega
    rw [←a,←b]
    exact_mod_cast h
  have aa : A*Q ≤ 2*H*Y := Int.ediv_mul_le _ qp.ne'
  have bb : (B+1)*H ≤ 3*Y := by
    have u : B*H≤2*Y := Int.ediv_mul_le _ hp.ne'
    have v : H≤Y := x.bound
    linarith
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ 2*A*(B+1)*Q*H := by gcongr
    _ = 2*(A*Q)*((B+1)*H) := by ring
    _ ≤ 2*(2*H*Y)*(3*Y) := by gcongr
    _ = _ := by ring

theorem count_pairs (x : InBox p Y) (qp : 0<Q) (S : Finset Row)
    (good : ∀ q ∈ S, InBox q Y ∧ Q ∣ area p q) :
    (S.card:ℤ)*Q ≤ Q+12*Y^2 := by
  have u : S.card ≤ (S.erase p).card + 1 := by
    by_cases hp : p ∈ S
    · rw [card_erase_of_mem hp];omega
    · rw [erase_eq_of_notMem hp];omega
  have v := count_nonzero x qp (S.erase p) (fun q hq => by
    obtain ⟨a,b⟩ := mem_erase.mp hq
    exact ⟨(good q b).1,(good q b).2,fun h => a (area_zero x (good q b).1 h).symm⟩)
  have k : (S.card:ℤ) ≤ ((S.erase p).card:ℤ)+1 := by exact_mod_cast u
  linarith [mul_le_mul_of_nonneg_right k qp.le]

#print axioms area_zero
#print axioms slot_inj
#print axioms code_bound
#print axioms count_nonzero
#print axioms count_pairs

end ThreeCubesResearch.FX.Critical

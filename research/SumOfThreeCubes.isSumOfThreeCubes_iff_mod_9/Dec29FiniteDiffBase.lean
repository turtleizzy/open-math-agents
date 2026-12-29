import Dec29StationaryHard

/-! A binary point with a controlled unit error in the direction of the exchange. -/
namespace ThreeCubesResearch.FiniteDiff

open Stationary

variable {m U c g : ℤ} {j : ℕ}

theorem base (hu : UnitOne U) (hc : UnitOne c) (he : (9:ℤ) ∣ m-U) (g : ℤ)
    (hj : 2 ≤ j) :
    let P := (3:ℤ)^j
    ∃ r v B : ℤ, m = U*r^3 + 6*c*U*r*P^4*v^2 + 2*g*P^6*v^3 + P^6*B ∧
      UnitOne r ∧ UnitOne v ∧ (3:ℤ) ∣ B-2 ∧ |r| ≤ 3*P^4 ∧ |v| ≤ P^2 := by
  let P := (3:ℤ)^j
  have he₁ : (9:ℤ) ∣ (m-6*c*U*P^4)-U := by
    rw [sub_right_comm]
    apply dvd_sub he
    apply dvd_mul_of_dvd_right
    unfold P
    rw [←pow_mul]
    exact pow_dvd_pow 3 (by omega : 2 ≤ j*4)
  obtain ⟨r,w,er,hr,hR⟩ := cube (a:=U) (by rw [hu.eq];exact one_ne_zero) he₁
    (by decide : (0:ℤ)<1) 0 (j*4)
  rw [pow_mul] at er
  rw [one_mul,sub_zero,mul_one,pow_mul] at hR
  change UnitOne r at hr
  let k := j*2-1
  have hk : 3*(3:ℤ)^k = P^2 := by
    unfold P
    rw [←pow_succ',←pow_mul]
    congr 1
    unfold k
    omega
  obtain ⟨s,hs⟩ : (3:ℤ) ∣ 3^k := dvd_pow_self _ (by unfold k; omega : k ≠ 0)
  have he₂ : (3:ℤ) ∣ 2*c*U+3*w-2*3^k-2*c*U*r := by
    obtain ⟨l,hl⟩ := hr
    exact ⟨w-2*s-2*c*U*l,by linear_combination -2*hs-2*c*U*hl⟩
  have h2 : ((2*c*U*r:ℤ):ZMod 3) ≠ 0 := by
    push_cast
    rw [hc.eq,hu.eq,hr.eq]
    decide
  obtain ⟨v,a,ev,hv,hV⟩ := square h2 (2*g*s) he₂ (by decide : (0:ℤ)<1) 0 k
  rw [one_mul,sub_zero,mul_one,hk] at hV
  refine ⟨r,v,2+3*a,?_,hr,hv,⟨a,by ring⟩,hR,hV⟩
  change m-6*c*U*P^4 = U*r^3+9*P^4*w at er
  change m = U*r^3 + 6*c*U*r*P^4*v^2 + 2*g*P^6*v^3 + P^6*(2+3*a)
  linear_combination er + 3*P^4*ev + P^4*(2+3*a+2*g*v^3)*hk - 6*g*P^4*v^3*hs

lemma choose_base (hm : UnitOne m) (hj : 2 ≤ j) :
    let P := (3:ℤ)^j
    ∃ c U g r v B : ℤ, 3*U=2+c^3 ∧ 3*g=c^6-4 ∧ |c| ≤ 7 ∧
      UnitOne c ∧ UnitOne U ∧
      m = U*r^3 + 6*c*U*r*P^4*v^2 + 2*g*P^6*v^3 + P^6*B ∧
      UnitOne r ∧ UnitOne v ∧ (3:ℤ) ∣ B-2 ∧ |r| ≤ 3*P^4 ∧ |v| ≤ P^2 := by
  obtain ⟨c,U,hc,hu,e,_,cb,he⟩ := shape hm
  obtain ⟨g,hg⟩ : (3:ℤ) ∣ c^6-4 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    rw [hc.eq]
    decide
  obtain ⟨r,v,B,h⟩ := base hu hc he g hj
  exact ⟨c,U,g,r,v,B,e,hg.symm,cb,hc,hu,h⟩

#print axioms choose_base

end ThreeCubesResearch.FiniteDiff

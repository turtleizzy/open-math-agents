import Dec29StationaryLift

/-! Three successively shorter lifts in a basis adapted to the two tangent directions. -/
namespace ThreeCubesResearch.Stationary

def UnitOne (x : ℤ) := (3:ℤ) ∣ x-1

lemma UnitOne.eq {x : ℤ} (h : UnitOne x) : (x:ZMod 3) = 1 := by
  obtain ⟨q,hq⟩ := h
  have he : x = 1+3*q := by omega
  rw [he]
  push_cast
  rw [show (3:ZMod 3) = 0 by decide]
  ring

theorem three_lifts {m U c D : ℤ} (hu : UnitOne U) (hc : UnitOne c)
    (hn : (9:ℤ) ∣ m-U) (hd : 0 < D) (R T V : ℤ) (j : ℕ) (hj : 0 < j) :
    let P := (3:ℤ)^j
    ∃ r t v q : ℤ, m = U*r^3+P^4*(2*r*t^2+3*P^2*(2*c*U*r*v^2+3*P*q)) ∧
      UnitOne r ∧ UnitOne t ∧ UnitOne v ∧
      |D*r-R| ≤ D*(3*P^4) ∧ |D*(P^2*t)-T| ≤ D*(9*P^4) ∧ |D*(P^3*v)-V| ≤ D*(3*P^4) := by
  let P := (3:ℤ)^j
  have hp : (0:ℤ) < P := by unfold P; positivity
  have h : (9:ℤ) ∣ (m-2*P^4)-U := by
    rw [sub_right_comm]
    refine dvd_sub hn (dvd_mul_of_dvd_right ?_ _)
    unfold P
    rw [←pow_mul]
    exact pow_dvd_pow 3 (show 2 ≤ j*4 by omega)
  obtain ⟨r,w,er,hr,hR⟩ := cube (by rw [hu.eq];exact one_ne_zero) h hd R (j*4)
  rw [pow_mul] at er hR
  change m - 2*P^4 = U*r^3+9*P^4*w at er
  change UnitOne r at hr
  have he : (3:ℤ) ∣ 2+9*w-6*c*U*P^2-2*r := by
    obtain ⟨l,hl⟩ := hr
    exact ⟨3*w-2*c*U*P^2-2*l,by linear_combination -2*hl⟩
  have h2 : ((2*r:ℤ):ZMod 3) ≠ 0 := by push_cast;rw [hr.eq];decide
  obtain ⟨t,a,et,ht,hT⟩ := square h2 0 he
    (show 0 < D*P^2 by positivity) T (j*2+1)
  rw [pow_succ (3:ℤ) (j*2),pow_mul] at et hT
  have hv : (3:ℤ) ∣ 2*c*U+3*a-2*c*U*r := by
    obtain ⟨l,hl⟩ := hr
    exact ⟨a-2*c*U*l,by linear_combination -2*c*U*hl⟩
  have h3 : ((2*c*U*r:ℤ):ZMod 3) ≠ 0 := by
    push_cast
    rw [hr.eq,hu.eq,hc.eq]
    decide
  obtain ⟨v,q,ev,hv',hV⟩ := square h3 0 hv
    (show 0 < D*P^3 by positivity) V j
  refine ⟨r,t,v,q,?_,hr,ht,hv',?_,?_,?_⟩
  · change 2*c*U+3*a = _ + 3*P*q at ev
    change 2+9*w-6*c*U*P^2 = _ + 3*(P^2*3)*a at et
    change m = U*r^3+P^4*(2*r*t^2+3*P^2*(2*c*U*r*v^2+3*P*q))
    linear_combination er + P^4*et + 3*P^6*ev
  · exact hR.trans_eq (by ring)
  · rw [←mul_assoc D]
    exact hT.trans_eq (by ring)
  · rw [←mul_assoc D]
    exact hV.trans_eq (by ring)

#print axioms three_lifts

end ThreeCubesResearch.Stationary

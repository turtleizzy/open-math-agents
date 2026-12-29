import Dec29ICNDyadicSmall

/-! Arithmetic at the outer and inner dyadic walls. -/
namespace ThreeCubesResearch.ICN.Dyadic
open Polynomial

theorem no_mod_two (x y z : P) (h : x^3+y^3+z^3=X) : False := by
  classical
  let L:=GaloisField 2 2
  let _ : Fintype L:=Fintype.ofFinite L
  have ca : Fintype.card L=4 := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have fix (a:L) : (a^3)^2=a^3 := by
    by_cases z:a=0
    · simp [z]
    have g:=FiniteField.pow_card_sub_one_eq_one a z
    rw [ca] at g
    change a^3=1 at g
    rw [g,one_pow]
  have b : (Finset.univ : Finset L) ⊆ {0,1} := by
    intro a _
    let f:=eval₂RingHom (algebraMap K L) a
    have e:=congrArg f h
    rw [map_add,map_add,map_pow,map_pow,map_pow,show f X=a by simp [f]] at e
    have g : a^2=a := by
      rw [←e,add_pow_expChar,add_pow_expChar,fix,fix,fix]
    have v : a*(a-1)=0 := by linear_combination g
    simpa only [Finset.mem_insert,Finset.mem_singleton,sub_eq_zero] using mul_eq_zero.mp v
  have k:=Finset.card_le_card b
  rw [Finset.card_univ,ca] at k
  norm_num at k

theorem denominator_separation {a b c : ℤ}
    (a0 : a<0) (c0 : a<c)
    (bound : -5 ≤ a) (eq : 2*a+b=3*c) : -2 ≤ b ∧ -4 ≤ c := by omega

theorem first_pole {a c : ℤ} (ab : -3 ≤ a) (an : a<0)
    (eq : 3*c=1+2*a) {m w:ℤ} (lo : 1 ≤ m) (hi : m ≤ 5+a) (fr : m=1 → 0 ≤ a) (ord : 2*m+1=3*w) : False := by
  omega

theorem last_pole {e i j k w : ℤ} (hi : j ≤ 5) (p : 0<k)
    (ds : i=j*e-k) (st : j*(e-1)+2 ≤ i) (eq : 3*w=1-2*k) :
    k=2 ∧ (i=4*e-2 ∨ i=5*e-2) := by
  rw [mul_sub,mul_one] at st
  have a : k=2 ∧ (j=4 ∨ j=5) := by omega
  constructor
  · exact a.1
  · rcases a.2 with h|h
    · left;rw [ds,h,a.1]
    · right;rw [ds,h,a.1]

theorem first_lift (a b c : ℤ) (ha : 2∣a) (hb : 2∣b) (hc : 2∣c)
    (h : 3*a^2*b-24*a*b^2+64*b^3+c^3=4) : False := by
  obtain ⟨x,rfl⟩:=ha
  obtain ⟨y,rfl⟩:=hb
  obtain ⟨z,rfl⟩:=hc
  have d : (8:ℤ)∣4 := by
    use 3*x^2*y-24*x*y^2+64*y^3+z^3
    linear_combination -h
  omega

#print axioms no_mod_two
#print axioms denominator_separation
#print axioms first_pole
#print axioms last_pole
#print axioms first_lift
end ThreeCubesResearch.ICN.Dyadic
